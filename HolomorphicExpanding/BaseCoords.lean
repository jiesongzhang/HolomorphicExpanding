import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Complex.Basic

noncomputable section
open scoped Manifold
namespace HolomorphicExpanding
abbrev Coord (d : ℕ) := Fin d → ℂ
abbrev CI (d : ℕ) := 𝓘(ℂ, Coord d)
abbrev RI (d : ℕ) := 𝓘(ℝ, Coord d)
end HolomorphicExpanding
end
