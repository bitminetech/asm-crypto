import Proofs.BlsPsi.RISCVSelectMany
import Proofs.BlsPsi.RISCVContext
import Proofs.BlsFp2Inverse.RISCVWindows

set_option maxRecDepth 16000

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access reg_advance reg_put pc_put pc_advance)
open Crypto.BlsPsi2 (finiteMask)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.BlsPsi2.RISCVScalar (addImmediate step_addi)
open Crypto.BlsPsi2.RISCV64 (moveReg move_effect loadImmediate immediate_effect)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.HMACSHA256 (regionSlice_valid frame_base_end)
open Crypto.Keccak256 (byteLength)

def selectArguments : List Op :=
  [moveReg 13 18,moveReg 14 2,moveReg 15 9,moveReg 16 20,addImmediate 12 0 36 4]

theorem select_arguments_checked : checkFragment riscvInstructions 226 selectArguments = true := by decide +kernel

structure SelectArguments (s t : CPU) : Prop where
  pc : t.pc = s.pc+12#64
  old : t.reg 13 = s.reg 18
  src : t.reg 14 = s.reg 2
  dst : t.reg 15 = s.reg 9
  mask : t.reg 16 = s.reg 20
  count : t.reg 12 = 36#64
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem

theorem select_arguments (s : CPU) : SelectArguments s (runDecoded selectArguments s) := by
  constructor <;> simp (config := {decide := true}) only [selectArguments,runDecoded,List.foldl_cons,
    List.foldl_nil,move_effect,step_addi,Crypto.RISCV64.reg_zero,BitVec.zero_add,reg_put,reg_advance,pc_put,pc_advance,
    if_pos,if_neg,BitVec.add_assoc] <;> rfl

structure BeforeSelect {base : Addr} (c : Invocation base) (s : CPU) (finite : Bool) : Prop where
  pc : s.pc = base+226#64
  stack : s.reg 2 = c.cpu.reg 2-400#64
  result : s.reg 9 = c.cpu.reg 11
  point : s.reg 18 = c.cpu.reg 10
  mask : s.reg 20 = finiteMask finite
  context : Context c s

structure SelectionEntry {base : Addr} (c : Invocation base) (s : CPU) (finite : Bool) : Prop where
  pc : s.pc = base+238#64
  stack : s.reg 2 = c.cpu.reg 2-400#64
  result : s.reg 15 = (resultArea c.cpu).base
  old : s.reg 13 = (pointArea c.cpu).base
  new : s.reg 14 = (scratch c.cpu).base
  mask : s.reg 16 = finiteMask finite
  count : s.reg 12 = 36#64
  context : Context c s

theorem selection_entry {base : Addr} {c : Invocation base} {s : CPU} {finite : Bool} (b : BeforeSelect c s finite) :
    Replay riscvInstructions base s (observations selectArguments s) (runDecoded selectArguments s) ∧
      SelectionEntry c (runDecoded selectArguments s) finite := by
  have a := select_arguments s
  have path := fragment_replay select_arguments_checked b.pc (b.context.mapped.loaded .wrapper)
    (b.context.mapped.grants .wrapper) (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) (by decide +kernel))
  refine ⟨path,⟨a.pc.trans (by rw [b.pc,BitVec.add_assoc]; rfl),a.stack.trans b.stack,a.dst.trans b.result,
    a.old.trans b.point,?_,a.mask.trans b.mask,a.count,b.context.advance path⟩⟩
  rw [scratch_shape]
  exact a.src.trans b.stack

theorem selection_text {base : Addr} {c : Invocation base} {s : CPU} {finite : Bool}
    (e : SelectionEntry c s finite) : SelectionText base s := by
  have main := (e.context.mapped.sail .wrapper).window.noWrap
  have small : (wrapperRegion base).Valid := by
    change base.toNat+byteLength riscvInstructions+2 ≤ 2^64 at main
    change base.toNat+byteLength riscvInstructions ≤ 2^64
    omega
  refine ⟨small,e.context.mapped.loaded .wrapper,e.context.mapped.grants .wrapper,?_⟩
  have dst : copiedRegion (s.reg 15) 36 = resultArea c.cpu := by rw [e.result]; rfl
  rw [dst]
  intro p h
  refine c.separated p (.inl h.2) (.inl ⟨.wrapper,?_⟩)
  have hi := h.1.2
  change p.toNat < base.toNat+byteLength riscvInstructions at hi
  exact ⟨h.1.1,by change p.toNat < base.toNat+(byteLength riscvInstructions+2); omega⟩

theorem selection_rights {base : Addr} {c : Invocation base} {s : CPU} {finite : Bool}
    (e : SelectionEntry c s finite) : RegionRights s := by
  have dst : copiedRegion (s.reg 15) 36 = resultArea c.cpu := by rw [e.result]; rfl
  have old : copiedRegion (s.reg 13) 36 = pointArea c.cpu := by rw [e.old]; rfl
  have src : copiedRegion (s.reg 14) 36 = scratch c.cpu := by rw [e.new]; rfl
  have srcValid : (scratch c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1648+288 ≤ 2048; decide)
  have aligned : (scratch c.cpu).base.toNat % 8 = 0 := by
    rw [scratch_shape]
    have finish := frame_base_end (c.cpu.reg 2) 400 (by have h := c.stackAvailable; change 2048 ≤ _ at h; omega)
    change (c.cpu.reg 2-400#64).toNat+400 = (c.cpu.reg 2).toNat at finish
    change (c.cpu.reg 2-400#64).toNat % 8 = 0
    have a := c.stackAligned
    omega
  refine ⟨dst.symm ▸ c.result.extent,old.symm ▸ c.point.extent,src.symm ▸ srcValid,?_,?_,?_,?_,?_⟩
  · rw [dst,src]
    exact fun p h => c.resultStack p ⟨h.1,scratch_inside c p h.2⟩
  · rw [dst,old]; exact c.resultPoint
  · intro i fits; rw [e.old]
    exact range_read c.point.extent c.point.aligned (fun p h => e.context.canRead p (c.readPoint p h))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 288; omega)
  · intro i fits; rw [e.new]
    exact range_read srcValid aligned (fun p h => e.context.canRead p (c.readStack p (scratch_inside c p h)))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 288; omega)
  · intro i fits; rw [e.result]
    exact range_write c.result.extent c.result.aligned (fun p h => e.context.canWrite p (c.writeResult p h))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 288; omega)

end Crypto.BlsPsi.RISCV64
