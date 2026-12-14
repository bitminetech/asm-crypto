import Proofs.BlsG1AddAffine.X86ADXEmitOne
import Proofs.BlsG1AddAffine.ARMZeroOutput

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4200000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (fillZ fill_z zWrites WriteWord clear_register)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append wordRegion)

def prepareZero := [⟨.lea .q .rcx (fromReg .rbx 96#64),4⟩,zeroResult]

def emitZeroCode := prepareZero ++ fillZ 6

theorem zero_site : checkFragment 0x300 emitZeroCode = true := by decide +kernel

private theorem writes_zero (m : Arm64.Memory) (dst : Val) (n : Nat) (fits : n ≤ 6) :
    storeWords dst m (zWrites n) = writeWords m (dst+96#64) (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zWrites,storeWords_append,ih (by omega)]
    simp only [storeWords,writeWords,wordRegion,pointRegion,slice]
    have address : dst + BitVec.ofNat 64 (8*(n%6+12)) = dst+96#64+BitVec.ofNat 64 (8*n) := by
      change _ = dst+BitVec.ofNat 64 96+BitVec.ofNat 64 (8*n)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      congr 2
      rw [Nat.mod_eq_of_lt (by omega : n < 6)]
      omega
    rw [address]
    rfl

structure ZeroWritten {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  pc : out.rip = base+0x330#64
  mem : byteView out.mem = writeWords (byteView s.mem) ((layout c.cpu).destination+96#64) (fun _ => 0) 6
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  placed : Placed base out
  frame : ∀ p, ¬(slice (pointRegion (layout c.cpu).destination) 96 48).Contains p → out.mem.read p = s.mem.read p

theorem emit_zero {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base+0x300#64) (dest : s.regs.get .rbx = (layout c.cpu).destination)
    (live : s.ms = none) (placed : Placed base s) :
    LinkedReplay (family base) c.authority s (wrapperEvents emitZeroCode s) (execute emitZeroCode s) ∧
      ZeroWritten c s (execute emitZeroCode s) := by
  let mid := execute prepareZero s
  have head : mid.regs.get .rcx = (layout c.cpu).destination+96#64 ∧ mid.regs.get .rax = 0#64 ∧
      mid.rip = s.rip+6#64 ∧ mid.ms = none ∧ mid.mem = s.mem ∧ mid.regs.get .rsp = s.regs.get .rsp := by
    simp (config := {decide := true}) [mid,prepareZero,zeroResult,execute,lea_reg,clear_register,live,
      Regs.get_set_ne,Regs.get_set_same,dest,BitVec.add_assoc]
  obtain ⟨cursor,zero,next,active,unchanged,sp⟩ := head
  have write (i : Fin 18) : WriteWord c.authority ((layout c.cpu).destination+BitVec.ofNat 64 (8*i.val)) := by
    intro j fits
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ (by change _ < 144; have := i.isLt; omega))
  obtain ⟨result, data⟩ := fill_z mid c.authority (layout c.cpu).destination active zero cursor write 6 (by decide)
  have eq : execute emitZeroCode s = execute (fillZ 6) mid := execute_append _ _ _
  have outLive : (execute emitZeroCode s).ms = none := eq.symm ▸ result.live
  have grants : DataGrants c.authority emitZeroCode s := by
    rw [emitZeroCode,data_grants_append]
    exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,data⟩
  obtain ⟨_,path,_,rfl⟩ := wrapper_replay zero_site pc (placed.images .wrapper) (c.codeRights .wrapper) grants outLive
  have mem : byteView (execute emitZeroCode s).mem =
      writeWords (byteView s.mem) ((layout c.cpu).destination+96#64) (fun _ => 0) 6 := by
    rw [eq,result.memory,unchanged,writes_zero _ _ 6 (by decide)]
  refine ⟨path,⟨?_,mem,?_,outLive,placed.after path c.codeRights,?_⟩⟩
  · rw [eq,result.pc,next,pc]
    simp [BitVec.add_assoc]
  · rw [eq,result.stable .rsp (by decide),sp]
  · intro p away
    rw [← byteView_read _ p,mem]
    exact (read8_of_cell p (writeWords_outside _ _ _ _ p (caller_outside_delta _
      (slice_valid _ 96 48 c.outputValid (by change _ ≤ 144; decide) (by decide)) p away))).trans (byteView_read s.mem p)

end Crypto.BlsG1AddAffine.X86_64.ADX
