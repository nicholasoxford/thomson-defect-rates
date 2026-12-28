module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-!
# Gluing locally constant changes of frame on a contracted compact domain

A frame assignment at one time of a contraction propagates to any time
where each point shares a chart with its previous image. The tube lemma
gives this condition uniformly around each time. Connectedness propagates
existence from a constant slice to the desired slice.

Only associativity and the cocycle law are used. There is no requirement
that the developing map be injective or that there be one global chart.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set Filter Topology

variable {I G X T : Type*} [TopologicalSpace X] [Semigroup G]

def Cocycles (U : I → Set X) (D : I → I → G) : Prop :=
  ∀ p : X, ∀ i j k : I, p ∈ U i → p ∈ U j → p ∈ U k → D i j * D j k = D i k

def FrameChoice (U : I → Set X) (D : I → I → G) : Prop :=
  ∃ A : X → I → G,
    (∀ p i, p ∈ U i → ∀ᶠ q in 𝓝 p, A q i = A p i) ∧
    ∀ p i j, p ∈ U i → p ∈ U j → A p i * D i j = A p j

theorem FrameChoice.step {U V : I → Set X} {D : I → I → G}
    (old : FrameChoice U D)
    (ou : ∀ i, IsOpen (U i)) (ov : ∀ i, IsOpen (V i))
    (cv : Cocycles V D)
    (share : ∀ p, ∃ i, p ∈ U i ∧ p ∈ V i) : FrameChoice V D := by
  obtain ⟨A,localA,matchA⟩ := old
  choose k ku kv using share
  let B (p : X) (i : I) := A p (k p) * D (k p) i
  have eval (p : X) (i j : I) (hi : p ∈ V i) (hu : p ∈ U j) (hv : p ∈ V j) :
      B p i = A p j * D j i := by
    unfold B
    rw [← matchA p (k p) j (ku p) hu,mul_assoc,cv p (k p) j i (kv p) hv hi]
  refine ⟨B,?_,?_⟩
  · intro p i hi
    filter_upwards [(ou _).mem_nhds (ku p),(ov _).mem_nhds (kv p),
      (ov _).mem_nhds hi,localA _ _ (ku p)] with q hu hv hqi same
    rw [eval q i (k p) hqi hu hv,same]
  · intro p i j hi hj
    unfold B
    rw [mul_assoc,cv p (k p) i j (kv p) hi hj]

variable [CompactSpace X] [TopologicalSpace T] [PreconnectedSpace T]

/-- For an open cover of a homotopy, one chart covering the initial
slice and a constant cocycle suffice to align every chart on the last slice. -/
theorem frameChoice_of_contraction (U : T → I → Set X) (D : I → I → G)
    (op : ∀ i, IsOpen {z : T × X | z.2 ∈ U z.1 i})
    (cover : ∀ t p, ∃ i, p ∈ U t i)
    (coc : ∀ t, Cocycles (U t) D)
    (t₀ t₁ : T) (anchor : ∃ i, ∀ p, p ∈ U t₀ i) :
    FrameChoice (U t₁) D := by
  have slice (t : T) (i : I) : IsOpen (U t i) :=
    (op i).preimage (show Continuous (fun p : X => (t,p)) from
      continuous_const.prodMk continuous_id')
  have linked (t : T) : ∀ᶠ s in 𝓝 t, ∀ p, ∃ i, p ∈ U t i ∧ p ∈ U s i := by
    let V : Set (T × X) := ⋃ i, (univ ×ˢ U t i) ∩ {z | z.2 ∈ U z.1 i}
    have vo : IsOpen V := isOpen_iUnion fun i =>
      (isOpen_univ.prod (slice t i)).inter (op i)
    have inside : {t} ×ˢ (univ : Set X) ⊆ V := by
      rintro ⟨s,p⟩ ⟨hs,_⟩
      change s = t at hs
      subst s
      obtain ⟨i,hi⟩ := cover t p
      exact mem_iUnion.mpr ⟨i,⟨mem_univ _,hi⟩,hi⟩
    obtain ⟨a,b,oa,_,ha,hb,sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ vo inside
    filter_upwards [oa.mem_nhds (ha (mem_singleton t))] with s hs
    intro p
    have h : (s,p) ∈ V := sub ⟨hs,hb (mem_univ _)⟩
    obtain ⟨i,⟨_,hi⟩,hj⟩ := mem_iUnion.mp h
    exact ⟨i,hi,hj⟩
  let Propagate (s t : T) := FrameChoice (U s) D → FrameChoice (U t) D
  have near (t : T) : ∀ᶠ s in 𝓝 t, Propagate t s ∧ Propagate s t := by
    filter_upwards [linked t] with s share
    have rev (p : X) : ∃ i, p ∈ U s i ∧ p ∈ U t i := by
      obtain ⟨i,h,k⟩ := share p
      exact ⟨i,k,h⟩
    exact ⟨fun h => h.step (slice t) (slice s) (coc s) share,
      fun h => h.step (slice s) (slice t) (coc t) rev⟩
  have trans : IsTrans T Propagate := ⟨fun _ _ _ f g h => g (f h)⟩
  apply PreconnectedSpace.induction₂' Propagate near trans t₀ t₁
  obtain ⟨i,hi⟩ := anchor
  exact ⟨fun _ j => D i j,fun _ _ _ => Eventually.of_forall fun _ => rfl,
    fun p j k hj hk => coc t₀ p i j k (hi p) hj hk⟩

end Thomson.DyadicGeo
