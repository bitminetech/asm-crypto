import Proofs.Secp256k1Sign.ARMPowerPath
import Proofs.Secp256k1Sign.ARMPointContext

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents

structure ScalarContext (os : SignImage.ARM64.System) (base : BitVec 64) (sp pool : BitVec 64) (s : State) : Prop where
  point : PointContext os base sp s
  data : PowerData s.mem sp pool (base + 0x19c0#64) 928
  table : Readable s.mem (orderRecord pool)
  exponent : Readable s.mem ⟨(base + 0x19c0#64),32⟩
  code : ∀ j, (scalarAt j).right ≠ none → (leafImage os base j).CodeLoaded s.mem
  clear : ∀ j, (scalarAt j).right ≠ none → CodeClear sp 928 (leafImage os base j)

variable {os base sp pool v b} {j : Fin 9} {s t : State}

theorem ScalarContext.transfer (h : ScalarContext os base sp pool s)
    (same : Stable s.mem t.mem sp 928) (w : NativeWindow t.mem sp 928) :
    ScalarContext os base sp pool t := by
  refine ⟨h.point.transfer same w,h.data.transport same,⟨h.table.valid,?_⟩,⟨h.exponent.valid,?_⟩,
    ?_,h.clear⟩
  · intro p hp
    rw [same.read h.data.shape.away p hp]
    exact h.table.read p hp
  · intro p hp
    rw [same.read h.data.away p hp]
    exact h.exponent.read p hp
  · exact fun j hj => stable_code same (h.clear j hj) (h.code j hj)

theorem ScalarContext.access (h : ScalarContext os base (s.sp) (s.readReg64 .x26) s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (scalarPC j.val)) :
    ScalarAccess os base j s := by
  rw [(scalar_offsets j).1] at pc
  exact ⟨pc,h.point.code,live⟩

theorem ScalarContext.enter (h : ScalarContext os base (s.sp) (s.readReg64 .x26) s)
    (access : ScalarAccess os base j s) :
    ScalarContext os base (s.sp) (s.readReg64 .x26) (scalarEntry os j s) := by
  apply h.transfer access.stable
  rw [access.called.memory,access.setup.memory]
  exact h.point.mul.window

theorem ScalarContext.leaf (h : ScalarContext os base (s.sp) (s.readReg64 .x26) s)
    (access : ScalarAccess os base j s) (state : ScalarState s.mem (s.sp) j.val v)
    (right : (scalarAt j).right = some b) :
    LeafStart os base j s v b := by
  have child := h.enter access
  have ne : (scalarAt j).right ≠ none := by rw [right]; simp
  exact ⟨access,⟨child.data.shape,child.data.literal,access.values state,right⟩,child.point.mul.window,
    child.table,child.code j ne⟩

theorem ScalarContext.power (h : ScalarContext os base (s.sp) (s.readReg64 .x26) s)
    (access : ScalarAccess os base 6 s) (state : ScalarState s.mem (s.sp) 6 v) :
    PowerStart os base s v := by
  have child := h.enter access
  exact ⟨access,state,child.point.affine,child.data,child.table,child.exponent,h.point.aligned⟩

end Crypto.Secp256k1.Sign.ARM64
