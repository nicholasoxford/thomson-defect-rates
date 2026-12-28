module

public import GeoBasis
public import GeoColumn
public import GeoGerms
public import GeoMaps

@[expose] public section

/-!
# Developing a neighborhood of each circle

A local chart is a twice differentiable map into the complex plane,
extended constantly along radial lines. The changes of chart consist
of a sixth turn and a translation. No compatibility condition on the
derivatives or rotations of the maps is imposed separately.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Real Topology RoundCenter Spherical

def latitudeX (z : Center) (θ : ℝ) (p : Center) : Point :=
  (sin θ)⁻¹ • (cos θ • p.val - z.val)

def latitudeY (z : Center) (θ : ℝ) (p : Center) : Point :=
  (sin θ)⁻¹ • (latitudeAxis z).symm (generator 1 (latitudeAxis z p.val))

theorem latitudeX_eq (z : Center) {θ : ℝ} (hs : 0 < sin θ) (t : ℝ) :
    latitudeX z θ (latitude z (cos θ) t) = colat z θ t := by
  have e := latitude_colat_axis z hs t
  unfold latitudeX
  rw [← e,sub_sub_cancel,inv_smul_smul₀ hs.ne']

theorem latitudeY_eq (z : Center) {θ : ℝ} (hs : 0 < sin θ) (t : ℝ) :
    latitudeY z θ (latitude z (cos θ) t) = east z t := by
  rw [latitudeY,latitude_cos_val z hs,LinearIsometryEquiv.apply_symm_apply]
  have eq : generator 1 !₂[cos θ, sin θ*cos t, sin θ*sin t] =
      sin θ • (!₂[0,-sin t,cos t] : Point) := by
    change (!₂[0,-(sin θ*sin t),sin θ*cos t] : Point) = _
    ext i
    fin_cases i
    · exact (mul_zero (sin θ)).symm
    · exact (mul_neg (sin θ) (sin t)).symm
    · rfl
  rw [eq,map_smul,inv_smul_smul₀ hs.ne']
  rfl

structure MapFamily where
  maps : Center → Set Development
  regular : ∀ p Y, Y ∈ maps p → MapGerm Y p.val
  compatible : ∀ p Y Z, Y ∈ maps p → Z ∈ maps p →
    ∃ ξ b : ℂ, ξ^6 = 1 ∧ ∀ᶠ q in 𝓝 p.val, Y q = ξ*Z q + b
  local_chart : ∀ p Y, Y ∈ maps p → ∀ᶠ q in 𝓝 p, Y ∈ maps q


namespace MapFamily

variable (G : MapFamily)

def Models (F : Stretch) (j : ℕ) (z : Center) (θ : ℝ) (hs : 0 < sin θ) : Prop :=
  ∀ t : ℝ, ∃ (Y : Development) (hy : Y ∈ G.maps (latitude z (cos θ) t))
    (pos : orientation Y (latitude z (cos θ) t).val (colat z θ t) (east z t)) (sign : ℝ),
      F.Fits j (latitude z (cos θ) t) ((latitude_basis z hs t).axes sign)
        ((G.regular _ Y hy).jet pos)

private theorem lat_near {z : Center} {θ t : ℝ} {Y : Development}
    (hy : Y ∈ G.maps (latitude z (cos θ) t)) :
    ∀ᶠ r in 𝓝 t, Y ∈ G.maps (latitude z (cos θ) r) := by
  have c : Continuous (fun r : ℝ => (cos θ,r)) := continuous_const.prodMk continuous_id'
  have h := (latitude_cont z).comp c
  exact h.continuousAt.eventually (G.local_chart (latitude z (cos θ) t) Y hy)

private theorem lat_columns {z : Center} {θ t : ℝ} {Y : Development}
    (hs : 0 < sin θ) (hy : Y ∈ G.maps (latitude z (cos θ) t))
    (hpos : orientation Y (latitude z (cos θ) t).val (colat z θ t) (east z t)) :
    let u := (G.regular _ _ hy).jet hpos
    HasDerivAt (fun r => fderiv ℝ Y (latitude z (cos θ) r).val (colat z θ r))
      ((sin θ : ℂ)*u.ay + (cos θ : ℂ)*u.b) t ∧
    HasDerivAt (fun r => fderiv ℝ Y (latitude z (cos θ) r).val (east z r))
      ((sin θ : ℂ)*u.byy - (cos θ : ℂ)*u.a) t := by
  have germ := G.regular _ Y hy
  exact column_derivatives (j := germ.jet hpos) (A := fderiv ℝ Y)
    (latitude_deriv z hs t) (colat_deriv z θ t) (east_deriv z hs t)
    germ.second germ.tangent rfl rfl rfl rfl

theorem charts {F : Stretch} {j : ℕ} {z : Center} {θ : ℝ} {hs : 0 < sin θ}
    (h : G.Models F j z θ hs) : LatitudeCharts F j z θ := by
  let valid := fun p : Center => {ab : ℂ × ℂ | ∃ Y ∈ G.maps p,
    ab = (fderiv ℝ Y p.val (latitudeX z θ p),fderiv ℝ Y p.val (latitudeY z θ p))}
  refine ⟨valid,?_,?_⟩
  · intro p a b c d hab hcd
    obtain ⟨Y,hY,e⟩ := hab
    obtain ⟨Z,hZ,k⟩ := hcd
    obtain ⟨ξ,_,hξ,agree⟩ := G.compatible p Y Z hY hZ
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact column_transition hξ ((G.regular _ _ hY).rotate (G.regular _ _ hZ) agree) _ _
  · intro t
    obtain ⟨Y,hy,hpos,sign,fit⟩ := h t
    let base := fun r => (latitude z (cos θ) r).val
    have germ := G.regular _ Y hy
    let u := germ.jet hpos
    have pair := G.lat_columns (z := z) (t := t) hs hy hpos
    refine ⟨fun r => fderiv ℝ Y (base r) (colat z θ r),fun r => fderiv ℝ Y (base r) (east z r),
      u,_,rfl,rfl,?_,pair.1,pair.2,fit,latitude_direction z hs t sign⟩
    filter_upwards [G.lat_near (z := z) (θ := θ) (t := t) hy] with r hr
    refine ⟨Y,hr,?_⟩
    simp only [base,latitudeX_eq z hs,latitudeY_eq z hs]

end MapFamily
end Thomson.DyadicGeo
