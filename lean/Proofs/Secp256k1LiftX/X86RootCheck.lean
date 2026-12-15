import Proofs.Secp256k1LiftX.X86Paths
import Proofs.P256PointLoad.X86Finish

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)


open Crypto.P256.PointLoad.X86_64 (errorStatus scanWord xorCoordinate join slotWords assign assignLogic loadState xorState joinState load_step xor_step join_step error_step)

def compareOutput : List Instr :=
  [scanWord .r8 96, scanWord .r9 104, scanWord .r10 112, scanWord .r11 120,
   xorCoordinate .r8 32 5, xorCoordinate .r9 40 5, xorCoordinate .r10 48 5, xorCoordinate .r11 56 5,
   join .r8 .r9, join .r10 .r11, join .r8 .r10, errorStatus]

def compareResult : Instr := ⟨.jcc .ne 232#64, 6⟩
def successStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩

theorem comparison_image : checkPath 271 (compareOutput ++ [compareResult]) = true ∧
    checkPath 558 [successStatus] = true := by decide +kernel

structure OutputScan (s t : Cpu) : Prop where
  mask : t.regs.get .r8 = differenceMask (slotWords s 96) (slotWords s 32)
  accepts : t.flags.zf = true ↔ slotWords s 96 = slotWords s 32
  status : t.regs.get .rax = 5#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 54#64
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  tag : t.regs.get .r12 = s.regs.get .r12
  pool : t.regs.get .r15 = s.regs.get .r15
  running : t.ms = none

private def scanState (s : Cpu) : Cpu :=
  let loaded := loadState (loadState (loadState (loadState s .r8 96) .r9 104) .r10 112) .r11 120
  let mixed := xorState (xorState (xorState (xorState loaded .r8 32 5) .r9 40 5) .r10 48 5) .r11 56 5
  let merged := joinState (joinState (joinState mixed .r8 .r9) .r10 .r11) .r8 .r10
  assign merged .rax 5#64 5

private theorem scan_symbolic (s : Cpu) (live : s.ms = none) : execute compareOutput s = scanState s := by
  simp only [compareOutput, execute, List.foldl_cons, List.foldl_nil]
  simp only [load_step, xor_step, join_step, error_step, show ∀ a r k, (loadState a r k).ms = a.ms from fun _ _ _ => rfl,
    show ∀ a r k n, (xorState a r k n).ms = a.ms from fun _ _ _ _ => rfl,
    show ∀ a r q, (joinState a r q).ms = a.ms from fun _ _ _ => rfl, live, scanState]

theorem scan_effect (s : Cpu) (live : s.ms = none) : OutputScan s (execute compareOutput s) := by
  rw [scan_symbolic s live]
  have maskEquiv := mask_zero (slotWords s 96) (slotWords s 32)
  constructor <;> simp (config := {decide := true}) only [scanState, loadState, xorState, joinState, assign,
    assignLogic, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne,
    slotWords, differenceMask, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, beq_iff_eq, live]
  all_goals first | rfl | simpa only [slotWords, differenceMask, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using maskEquiv


theorem status_branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 238#64) = true) :
    step compareResult s = s.setRip (s.rip + if s.flags.zf then 6#64 else 238#64) := by
  unfold compareResult
  rw [step_jcc _ _ live (fun _ => by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)]
  cases flags : s.flags.zf <;> simp [Cc.eval, flags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.Secp256k1.LiftX.X86_64
