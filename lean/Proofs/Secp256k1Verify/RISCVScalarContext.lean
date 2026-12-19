import Proofs.Secp256k1Verify.RISCVPowerPath
import Proofs.Secp256k1Verify.RISCVPointContext

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order)
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents

structure ScalarContext (base : BitVec 64) (sp pool : BitVec 64) (s : CPU) : Prop where
  point : PointContext base sp s
  data : PowerData s.mem sp pool (base + 0x1948#64) 992
  table : Readable s.mem (orderRecord pool)
  exponent : Readable s.mem ⟨(base + 0x1948#64),32⟩
  code : ∀ j, (scalarAt j).right ≠ none → Crypto.Poly1305.RISCV64.loaded (PointAdd.RISCV64.fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) s
  exec : ∀ j, (scalarAt j).right ≠ none → Crypto.Poly1305.RISCV64.CodeGrants (PointAdd.RISCV64.fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) s
  clear : ∀ j, (scalarAt j).right ≠ none → ClearRange sp 992 (base + destination (operation (scalarSite j)))
    (Crypto.Keccak256.byteLength (PointAdd.RISCV64.fieldImage (fieldKind j)))

variable {base sp pool v b} {j : Fin 8} {s t : CPU}

theorem ScalarContext.transfer (h : ScalarContext base sp pool s)
    (same : Stable s.mem t.mem sp 992) (w : NativeWindow t.mem sp 992) :
    ScalarContext base sp pool t := by
  refine ⟨h.point.transfer same w,h.data.transport same,⟨h.table.valid,?_⟩,⟨h.exponent.valid,?_⟩,
    ?_,?_,h.clear⟩
  · intro p hp
    rw [same.read h.data.shape.away p hp]
    exact h.table.read p hp
  · intro p hp
    rw [same.read h.data.away p hp]
    exact h.exponent.read p hp
  · intro j hj k hk
    exact (congrArg UInt8.ofBitVec (same.read8 (h.clear j hj) k hk)).trans (h.code j hj k hk)
  · exact fun j hj => stable_exec same (h.clear j hj) (h.exec j hj)

theorem ScalarContext.access (h : ScalarContext base (s.reg 2) (s.reg 25) s)
    (pc : s.pc = base + BitVec.ofNat 64 (scalarPC j.val)) :
    ScalarAccess base j s := by
  rw [(scalar_offsets j).1] at pc
  exact ⟨pc,h.point.code,h.point.exec⟩

theorem ScalarContext.enter (h : ScalarContext base (s.reg 2) (s.reg 25) s)
    (access : ScalarAccess base j s) :
    ScalarContext base (s.reg 2) (s.reg 25) (scalarEntry j s) := by
  apply h.transfer access.stable
  rw [access.called.memory,access.setup.memory]
  exact h.point.mul.window

theorem ScalarContext.leaf (h : ScalarContext base (s.reg 2) (s.reg 25) s)
    (access : ScalarAccess base j s) (state : ScalarState s.mem (s.reg 2) j.val v)
    (right : (scalarAt j).right = some b) :
    LeafStart base j s v b := by
  have child := h.enter access
  have ne : (scalarAt j).right ≠ none := by rw [right]; simp
  exact ⟨access,⟨child.data.shape,child.data.literal,access.values state,right⟩,child.point.mul.window,
    child.table,child.code j ne,child.exec j ne,h.point.aligned⟩

theorem ScalarContext.power (h : ScalarContext base (s.reg 2) (s.reg 25) s)
    (access : ScalarAccess base 1 s) (state : ScalarState s.mem (s.reg 2) 1 v) :
    PowerStart base s v := by
  have child := h.enter access
  exact ⟨access,state,child.point.affine,child.data,child.table,child.exponent,h.point.aligned⟩

end Crypto.Secp256k1.Verify.RISCV64
