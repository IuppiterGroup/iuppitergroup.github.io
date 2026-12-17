-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- Lines from `import Mathlib` to the `AUDIT LEMMAS` marker are a mechanical copy of
-- openai/math lean/ComparatorChallenges/TruncatedVojta.lean (Apache-2.0): namespace renamed to
-- `Audit.Vojta`, module keywords removed, and the three `theorem ... := by sorry` turned into
-- `def ...Stmt : Prop := <same statement>` (TruncatedStmt, HeightBoundStmt, StrongBLStmt).
import Mathlib

/-!
# Truncated Vojta inequalities and strong Bombieri–Lang

The point field, counting function and Weil heights below fix the normalizations
in the bounded-degree height inequalities.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace Audit.Vojta

-- Use the same instance for scheme morphisms as the solution.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {X Y : Scheme.{0}} {k : Type} [Field k]

abbrev sp (R : Type) [CommRing R] := Spec (.of R)
abbrev spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed immersion in some finite projective space over Y. -/
def Projective (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

/-! ### Line bundles -/

/-- Everywhere locally isomorphic to the structure sheaf. -/
def IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _)

abbrev O (x : X) := (X.presheaf.stalk x : Type)
abbrev stalk (L : X.Modules) (x : X) := (L.presheaf.stalk x : Type)
abbrev germ (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : stalk L x :=
  L.presheaf.germ U x hx s

abbrev presheaf (L : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := L.val

scoped instance (L : X.Modules) (x : X) : Module (O x) (stalk L x) :=
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (presheaf L).presheaf x))

def Generates (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (O x) {germ L s x hx} = ⊤

abbrev pb (f : Y ⟶ X) (L : X.Modules) := (Scheme.Modules.pullback f).obj L

open MonoidalCategory in
def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf L ⊗ presheaf M :)

def tensorPow (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

def Ample (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (_ : 0 < n), let M := tensorPow L n
    ∃ (s : Γ(M, ⊤)) (U : X.affineOpens), x ∈ U.1 ∧ (∀ y, y ∈ U.1 ↔ Generates M s y trivial)

abbrev globals (π : X ⟶ sp k) (L : X.Modules) : Module k Γ(L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

def dimensionOfSections (π : X ⟶ sp k) (L : X.Modules) :=
  letI := globals π L
  Module.finrank k Γ(L, ⊤)

def Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

/-! ### Divisors and canonical line -/

def vanishing (D : Set X) : X.IdealSheafData :=
  .vanishingIdeal (.closure D)

attribute [local instance high] ConditionallyCompletePartialOrderSup.toSupSet in
def idealAt (I : X.IdealSheafData) (x : X) : Ideal (O x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U x hx).hom

/-- Product of distinct members of a regular system of parameters. -/
def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

def HasSimpleNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (idealAt D x)

/-- Normal crossings étale locally. -/
def HasNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)

def IsEffectiveCartier (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
    a ∈ (Γ(X, U))⁰ ∧ D.ideal U = Ideal.span {a}

/-- Line of D: line with section cutting out D. -/
def LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x, ∃ e : stalk L x ≃ₗ[O x] O x,
    let a := e (germ L s x trivial)
    idealAt D x = Ideal.span {a} ∧ a ∈ (O x)⁰

/-- Free locally, rank n: local sections forming stalkwise bases. -/
def IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (O y) (stalk M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- Exterior product: alternating map of module sheaves. -/
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- P is exterior power sheaf via universal property. -/
def IsExteriorPower (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- Kähler differential sheaf via universal property
(Mathlib derivations into module sheaves). -/
def IsKaehlerDifferentialSheaf {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules),
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

/-! ### Heights and counts -/

abbrev supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x (IsLocalRing.closedPoint R)

abbrev Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

/-- Presents F=k(x) and the point over it. -/
structure FieldOfDefinition (x : AlgPt π) where
  F : IntermediateField k (AlgebraicClosure k)
  num : NumberField F
  finite : Module.Finite k F
  desc : Pt π F
  extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E

attribute [local instance] FieldOfDefinition.num

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

abbrev Primes (F : Type) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

abbrev integers (S : Finset (Primes k)) := Set.integer (S : Set (Primes k)) k

structure CountingModel (π : X ⟶ sp k) where
  S₀ : Finset (Primes k) -- infinite places implicit
  Y : Scheme.{0}
  model : Y ⟶ sp (integers S₀)
  proper : IsProper model
  j : X ⟶ Y
  genericFibre : IsPullback j π model (spMap (integers S₀).val.toRingHom)

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

def Good (M : CountingModel π) (w : Primes F) : Prop :=
  ∀ v ∈ M.S₀, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal

abbrev dvr (w : Primes F) := (w.valuation F).valuationSubring

def Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : Primes F) : Prop :=
  Good M w ∧ ∃ y : sp (dvr w) ⟶ M.Y,
    spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧ supp y ∈ closure (M.j '' D)

def logAbsoluteNorm (w : Primes F) := Real.log w.asIdeal.absNorm

def count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ :=
  (∑ᶠ w, if Hit M D x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

structure Model (π : X ⟶ sp k) (L : X.Modules) where
  Y : Scheme.{0}
  base : Y ⟶ sp (𝓞 k)
  proper : IsProper base
  j : X ⟶ Y
  genericFibre : IsPullback j π base (spMap (algebraMap (𝓞 k) k))
  ext : Y.Modules
  line : IsLine ext
  ident : pb j ext ≅ L

/-- Use arbitrary bases at stalks, hence also in fibres. -/
abbrev StalkCoordinates (L : X.Modules) := ∀ x, stalk L x ≃ₗ[O x] O x

/-- Value of a section. -/
def value {E : Type} [CommRing E] [IsLocalRing E] (b : StalkCoordinates L) {U : X.Opens}
    (s : Γ(L, U)) (x : sp E ⟶ X) (hx : supp x ∈ U) : E :=
  Scheme.stalkClosedPointTo x (b _ (germ L s _ hx))

attribute [local instance high] NormedField.toNormedCommRing ValuationRing.isLocalRing in
/-- A continuous Hermitian metric at infinity. Scale is norm of the basis vector.
Continuity means continuity of the norm in local frames in the usual topology
(on affines: pointwise convergence on the ring). -/
structure Hermitian (π : X ⟶ sp k) (b : StalkCoordinates L) where
  scale : (sp ℂ ⟶ X) → ℝ
  pos : ∀ x, 0 < scale x
  conj : ∀ x, scale (spMap (starRingEnd ℂ) ≫ x) = scale x
  continuous (U : X.Opens) (s : Γ(L, U)) (frame : ∀ x hx, Generates L s x hx)
      (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U)
      (σ : sp ℂ ⟶ sp k) :
    letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
    ContinuousOn (fun p : R →+* ℂ =>
      let x := spMap p ≫ i
      scale x * ‖value b s x (hi _)‖) {p | (spMap p ≫ i) ≫ π = σ}

abbrev Kv (w : Primes F) := w.adicCompletion F
abbrev valV (w : Primes F) : Valuation (Kv w) (WithZero (Multiplicative ℤ)) := Valued.v
abbrev Ov (w : Primes F) := (valV w).valuationSubring

def restrictSection (m : Model π L) {U : m.Y.Opens} (s : Γ(m.ext, U)) :
    Γ(L, m.j ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).app U s

def Extends (m : Model π L) (x : Pt π F) (w : Primes F) (y : sp (Ov w) ⟶ m.Y) : Prop :=
  spMap (Ov w).subtype ≫ y = spMap (algebraMap F (Kv w)) ≫ x.val ≫ m.j

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial ValuationSubring.isLocalRing in
/-- Order of a nonzero fibre vector in the model lattice: for any local
frame at the reduction (its value generates the lattice), the vector divided
by that value has the given order. Valuation multiplicative, exp(−1)
on a uniformizer. -/
def IsOrder (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : Primes F) (a : F) (n : ℤ) : Prop :=
  ∀ y, Extends m x w y →
    ∀ (U : m.Y.Opens) (_ : supp y ∈ U) (s : Γ(m.ext, U))
      (_ : ∀ z hz, Generates m.ext s z hz),
    ∃ hx, valV w (algebraMap F (Kv w) (a / value b (restrictSection m s) x.val hx)) =
      WithZero.exp (-n)

def ord (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (a : F) :=
  Classical.epsilon (IsOrder m b x w a)

def formula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (x : Pt π F) (a : F) : ℝ :=
  ((∑ᶠ w, logAbsoluteNorm w * ord m b x w a) -
    (∑ w : InfinitePlace F, w.mult *
      Real.log (H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

/-- Absolute logarithmic Weil height, up to bounded error. -/
def Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
    ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ C

/-! ### Theorem A -/

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
/-- The truncated Vojta inequality holds in bounded degree off a proper closed set. -/
def TruncatedStmt : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C 


end Arithmetic

/-! ### The exceptional locus -/

def Birat (f : Y ⟶ X) : Prop :=
  ∃ (U : Scheme.{0}) (i : U ⟶ Y),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

/-- Projective resolution with HasSimpleNormalCrossings reduced inverse boundary. -/
def Resolution (π : X ⟶ sp k) (D : Set X) (f : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ Smooth (f ≫ π) ∧ Projective (f ≫ π) ∧ Birat f ∧
    HasSimpleNormalCrossings (vanishing (f ⁻¹' D))

def logK (π : X ⟶ sp k) (D : Set X) (f : Y ⟶ X) :=
  logCanonicalBundle (f ≫ π) (vanishing (f ⁻¹' D))

def GeneralType (π : X ⟶ sp k) (D : Set X) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ X),
    Resolution π D f ∧ Big (f ≫ π) (logK π D f)

def IsPositiveDimensionalSubvariety (i : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ IsClosedImmersion i ∧ 0 < topologicalKrullDim Y

def exceptionalUnion (π : X ⟶ sp k) (D : Set X) : Set X :=
  D ∪ {x | ∃ (Y : Scheme.{0}) (i : Y ⟶ X),
    IsPositiveDimensionalSubvariety i ∧ i ⁻¹' D ≠ Set.univ ∧
      ¬ GeneralType (i ≫ π) (i ⁻¹' D) ∧ x ∈ Set.range i}

abbrev barMap (k : Type) [Field k] := spMap (algebraMap k (AlgebraicClosure k))
abbrev proj (π : X ⟶ sp k) := pullback.fst π (barMap k)
abbrev geom (π : X ⟶ sp k) := pullback.snd π (barMap k)

def Pair (π : X ⟶ sp k) (D : Set X) : Prop :=
  GeneralType (geom π) (proj π ⁻¹' D)

def E (π : X ⟶ sp k) (D : Set X) : Set X :=
  proj π '' exceptionalUnion (geom π) (proj π ⁻¹' D)

/-! ### Threshold -/

/-- For a section, multiplicity at x from the length of the cokernel at x. -/
def mult (L : X.Modules) (s : Γ(L, ⊤)) (x : X) :=
  Module.length (O x) (stalk L x ⧸ Submodule.span (O x) {germ L s x trivial})

def zeros (L : X.Modules) (s : Γ(L, ⊤)) :=
  ∑ᶠ x, (mult L s x).toNat

/-- Curve degree (algebraically closed ground field), taking differences. -/
def IsDegree (L : X.Modules) (d : ℤ) : Prop :=
  ∃ M, IsLine M ∧ ∃ (s : Γ(tensor L M, ⊤)) (t : Γ(M, ⊤)),
    s ≠ 0 ∧ t ≠ 0 ∧ d = (zeros (tensor L M) s : ℤ) - zeros M t

def degree (L : X.Modules) := Classical.epsilon (IsDegree L)

structure Curve (X : Scheme.{0}) where
  C : Scheme.{0}
  integral : IsIntegral C
  dim : topologicalKrullDim C = 1
  i : C ⟶ X
  closed : IsClosedImmersion i

def numClass (L : X.Modules) (c : Curve X) : ℝ := degree (pb c.i L)

def pseudoeff (X : Scheme.{0}) : Set (Curve X → ℝ) :=
  closure (Submodule.span {t : ℝ // 0 ≤ t}
    (numClass '' {L : X.Modules | ∃ D, IsEffectiveCartier D ∧ LineOf D L}) : Set (Curve X → ℝ))

def slopes (L H : X.Modules) : Set ℝ :=
  {t | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeff X}

def Tested (π : X ⟶ sp k) (D : Set X) (i : Y ⟶ X) : Prop :=
  IsPositiveDimensionalSubvariety i ∧ i ⁻¹' exceptionalUnion π D ≠ Set.univ

def samples (π : X ⟶ sp k) (D : Set X) (H : X.Modules) : Set (Set ℝ) :=
  {S | ∃ (Y : Scheme.{0}) (i : Y ⟶ X), Tested π D i ∧
    ∃ (V : Scheme.{0}) (f : V ⟶ Y), Resolution (i ≫ π) (i ⁻¹' D) f ∧
      S = slopes (logK (i ≫ π) (i ⁻¹' D) f) (pb (f ≫ i) H)}

def slopeThreshold (π : X ⟶ sp k) (D : Set X) (H : X.Modules) :=
  sInf (sSup '' samples (geom π) (proj π ⁻¹' D) (pb (proj π) H))

/-! ### Theorems B and C -/

attribute [local instance] FieldOfDefinition.num

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
/-- Every positive slope below the threshold gives a height bound outside the exceptional locus. -/
def HeightBoundStmt : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (_ : Projective π) [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (_ : IsLine H) (_ : Ample H)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H)
    (h_H : AlgPt π → ℝ) (_ : Weil H h_H),
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      supp x.val ∉ E π D → Module.finrank K P.F ≤ r →
      c * h_H x ≤ normalizedLogDiscriminant P.F + count M D P.desc + C 


/-- Sections of f. -/
def sectionsOf {X Y : Scheme.{0}} (f : X ⟶ Y) :=
  { s : Y ⟶ X // s ≫ f = 𝟙 Y }

/-- Base change of a section s along a. -/
def sectionBC {X Y T : Scheme.{0}} {f : X ⟶ Y} (s : sectionsOf f) (a : T ⟶ Y) :
    T ⟶ pullback f a :=
  pullback.lift (a ≫ s.val) (𝟙 T) (by rw [Category.assoc, s.property]; simp)

/-- Strong Bombieri–Lang for rational points and integral sections over finitely generated fields. -/
def StrongBLStmt : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π] (_ : Projective π)
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (E π D)ᶜ
    let incl := spMap (algebraMap K K')
    -- (i)
    (D = ∅ → Set.Finite {x : sp K' ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    -- (ii)
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := spMap (algebraMap A K')
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : sectionsOf m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good} 


-- AUDIT LEMMAS
/-! ## Audit lemmas (luppiter Group LLC, prepared with Claude)

Degenerate-value behaviour of the custom definitions, proved from the copied definitions.
Nothing here constructs a scheme; these lemmas pin down exactly which junk values can occur. -/

section AuditLemmas

/-! ### Slopes and the threshold (`sSup`/`sInf` junk values) -/

lemma slopes_nonneg {X : Scheme.{0}} (L H : X.Modules) : ∀ t ∈ slopes L H, 0 ≤ t :=
  fun _ ht => ht.1

lemma samples_nonneg {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ sp k} {D : Set X}
    {H : X.Modules} : ∀ S ∈ samples π D H, ∀ t ∈ S, 0 ≤ t := by
  rintro S ⟨Y, i, -, V, f, -, rfl⟩ t ht
  exact ht.1

lemma sInf_sSup_image_nonneg {𝒮 : Set (Set ℝ)} (h : ∀ S ∈ 𝒮, ∀ t ∈ S, 0 ≤ t) :
    0 ≤ sInf (sSup '' 𝒮) := by
  apply Real.sInf_nonneg
  rintro _ ⟨S, hS, rfl⟩
  exact Real.sSup_nonneg (h S hS)

lemma pos_sInf_sSup_image {𝒮 : Set (Set ℝ)} (h : ∀ S ∈ 𝒮, ∀ t ∈ S, 0 ≤ t)
    (hpos : 0 < sInf (sSup '' 𝒮)) :
    𝒮.Nonempty ∧ ∀ S ∈ 𝒮, S.Nonempty ∧ BddAbove S ∧ sInf (sSup '' 𝒮) ≤ sSup S := by
  have hbdd : BddBelow (sSup '' 𝒮) :=
    ⟨0, by rintro _ ⟨S, hS, rfl⟩; exact Real.sSup_nonneg (h S hS)⟩
  refine ⟨?_, fun S hS => ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  · have hle : sInf (sSup '' 𝒮) ≤ sSup S := csInf_le hbdd ⟨S, hS, rfl⟩
    refine ⟨?_, ?_, hle⟩
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty] at hle
      linarith
    · by_contra hnb
      rw [Real.sSup_of_not_bddAbove hnb] at hle
      linarith

lemma sInf_sSup_image_eq_zero {𝒮 : Set (Set ℝ)} (h : ∀ S ∈ 𝒮, ∀ t ∈ S, 0 ≤ t)
    (hbad : 𝒮 = ∅ ∨ ∃ S ∈ 𝒮, S = ∅ ∨ ¬ BddAbove S) : sInf (sSup '' 𝒮) = 0 := by
  apply le_antisymm _ (sInf_sSup_image_nonneg h)
  by_contra hlt
  have hlt' : 0 < sInf (sSup '' 𝒮) := lt_of_not_ge hlt
  obtain ⟨hne, hall⟩ := pos_sInf_sSup_image h hlt'
  rcases hbad with h0 | ⟨S, hS, hS'⟩
  · rw [h0] at hne; exact Set.not_nonempty_empty hne
  · obtain ⟨hSne, hSb, -⟩ := hall S hS
    rcases hS' with h1 | h1
    · rw [h1] at hSne; exact Set.not_nonempty_empty hSne
    · exact h1 hSb

variable {X : Scheme.{0}} {k : Type} [Field k]

/-- The slope threshold is never negative (all slopes are `≥ 0` and `sSup`/`sInf` junk is `0`). -/
theorem slopeThreshold_nonneg (π : X ⟶ sp k) (D : Set X) (H : X.Modules) :
    0 ≤ slopeThreshold π D H :=
  sInf_sSup_image_nonneg samples_nonneg

/-- **What the hypothesis `0 < c < slopeThreshold π D H` of `height_bound_on_open` forces.**
The family of samples is nonempty, and every sample (one per tested subvariety and resolution)
is a nonempty, bounded-above set of slopes whose supremum is at least the threshold. So the
hypothesis is not met through a junk value: it is the paper's `τ > 0` (uniform positivity of
the pseudoeffective thresholds `sup {t ≥ 0 : K_V + Δ - t f^*H psef}`). -/
theorem of_slopeThreshold_pos {π : X ⟶ sp k} {D : Set X} {H : X.Modules}
    (hpos : 0 < slopeThreshold π D H) :
    (samples (geom π) (proj π ⁻¹' D) (pb (proj π) H)).Nonempty ∧
      ∀ S ∈ samples (geom π) (proj π ⁻¹' D) (pb (proj π) H),
        S.Nonempty ∧ BddAbove S ∧ slopeThreshold π D H ≤ sSup S :=
  pos_sInf_sSup_image samples_nonneg hpos

/-- Conversely, a single empty or unbounded sample (or no sample at all) sends the threshold to
the junk value `0`, and then `height_bound_on_open` is vacuous for these data. -/
theorem slopeThreshold_eq_zero {π : X ⟶ sp k} {D : Set X} {H : X.Modules}
    (hbad : samples (geom π) (proj π ⁻¹' D) (pb (proj π) H) = ∅ ∨
      ∃ S ∈ samples (geom π) (proj π ⁻¹' D) (pb (proj π) H), S = ∅ ∨ ¬ BddAbove S) :
    slopeThreshold π D H = 0 :=
  sInf_sSup_image_eq_zero samples_nonneg hbad

/-- `height_bound_on_open` at given data is vacuous exactly when the threshold is `0`
(no `c` with `0 < c < slopeThreshold`). -/
theorem no_slope_of_threshold_zero {π : X ⟶ sp k} {D : Set X} {H : X.Modules}
    (h0 : slopeThreshold π D H = 0) : ¬ ∃ c : ℝ, 0 < c ∧ c < slopeThreshold π D H := by
  rintro ⟨c, hc, hlt⟩
  rw [h0] at hlt
  linarith

/-- If a scheme has no curves (`Curve V` empty), `Curve V → ℝ` is a point, the pseudoeffective
"cone" is everything, the slope set is `[0, ∞)` and its `sSup` is the junk value `0`. -/
lemma pseudoeff_eq_univ_of_isEmpty (V : Scheme.{0}) [IsEmpty (Curve V)] :
    pseudoeff V = Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true]
  have hg : g = 0 := funext fun c => isEmptyElim c
  rw [hg]
  exact subset_closure (Submodule.zero_mem _)

lemma slopes_eq_Ici_of_isEmpty {V : Scheme.{0}} [IsEmpty (Curve V)] (L H : V.Modules) :
    slopes L H = Set.Ici 0 := by
  ext t
  simp [slopes, pseudoeff_eq_univ_of_isEmpty]

lemma sSup_slopes_eq_zero_of_isEmpty {V : Scheme.{0}} [IsEmpty (Curve V)] (L H : V.Modules) :
    sSup (slopes L H) = 0 := by
  rw [slopes_eq_Ici_of_isEmpty]
  exact Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)

/-! ### `Classical.epsilon` definitions -/

/-- `degree` is a genuine solution of `IsDegree` whenever one exists (otherwise it is an
unspecified integer). -/
lemma degree_spec (L : X.Modules) (h : ∃ d, IsDegree L d) : IsDegree L (degree L) :=
  Classical.epsilon_spec h

lemma logCanonicalBundle_spec (π : X ⟶ sp k) (D : X.IdealSheafData)
    (h : ∃ L, IsLogCanonicalBundle π D L) :
    IsLogCanonicalBundle π D (logCanonicalBundle π D) :=
  Classical.epsilon_spec h

section Arith
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}
variable {F : Type} [Field F] [NumberField F] [Algebra k F]

omit [NumberField k] in
/-- If the point had no extension to the completed local ring, every integer would be an
"order", and `ord` would be junk. (Properness of the model rules this out mathematically; the
definition itself does not.) -/
lemma isOrder_of_no_extension (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : Primes F) (a : F) (h : ∀ y, ¬ Extends m x w y) (n : ℤ) : IsOrder m b x w a n :=
  fun y hy => absurd hy (h y)

omit [NumberField k] in
lemma ord_spec (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (a : F)
    (h : ∃ n, IsOrder m b x w a n) : IsOrder m b x w a (ord m b x w a) :=
  Classical.epsilon_spec h

/-- The truncated count is never negative. -/
lemma count_nonneg (M : CountingModel π) (D : Set X) (x : Pt π F) : 0 ≤ count M D x := by
  unfold count
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

/-- `finsum` junk: if infinitely many places were hit (e.g. a point lying on `D`), the count
would be `0`. The theorems exclude points on `D` (resp. `Z ⊇ D`), so this only matters off `D`,
where reduction meets `D` at finitely many places. -/
lemma count_eq_zero_of_infinite (M : CountingModel π) (D : Set X) (x : Pt π F)
    (h : (Function.support fun w : Primes F => if Hit M D x w then logAbsoluteNorm w else 0).Infinite) :
    count M D x = 0 := by
  unfold count
  rw [finsum_of_infinite_support h, zero_div]

end Arith

/-! ### Theorem C depends on the size of `E` -/

/-- If the exceptional locus `E π D` were all of `X`, part (i) of `strong_bombieri_lang` would be
trivially true: no `K'`-point has image in the empty complement. The challenge statement does not
assert that `E π D` is a proper (or closed) subset; the paper's Theorem geometric-bound does. -/
lemma rationalPoints_empty_of_good_empty {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (π : X ⟶ sp K) (good : Set X) (hg : good = ∅) :
    {x : sp K' ⟶ X | x ≫ π = spMap (algebraMap K K') ∧ Set.range x ⊆ good} = ∅ := by
  subst hg
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h
  exact h ⟨IsLocalRing.closedPoint K', rfl⟩

lemma subset_exceptionalUnion (π : X ⟶ sp k) (D : Set X) : D ⊆ exceptionalUnion π D :=
  Set.subset_union_left

end AuditLemmas

end Audit.Vojta

#print axioms Audit.Vojta.slopeThreshold_nonneg
#print axioms Audit.Vojta.of_slopeThreshold_pos
#print axioms Audit.Vojta.slopeThreshold_eq_zero
#print axioms Audit.Vojta.no_slope_of_threshold_zero
#print axioms Audit.Vojta.sSup_slopes_eq_zero_of_isEmpty
#print axioms Audit.Vojta.degree_spec
#print axioms Audit.Vojta.logCanonicalBundle_spec
#print axioms Audit.Vojta.isOrder_of_no_extension
#print axioms Audit.Vojta.ord_spec
#print axioms Audit.Vojta.count_nonneg
#print axioms Audit.Vojta.count_eq_zero_of_infinite
#print axioms Audit.Vojta.rationalPoints_empty_of_good_empty
