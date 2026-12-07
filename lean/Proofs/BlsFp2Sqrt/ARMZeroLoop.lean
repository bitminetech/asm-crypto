import Proofs.BlsFp2Sqrt.ARMZeroStep
import Proofs.BlsFp2Sqrt.ARMBranch
import Proofs.BlsFpSqrt.Words

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsFpNeg.ARM64 (readWords)

def scanZero : Nat → List Instr
  | 0 => []
  | n + 1 => checkZero ++ scanZero n

def zeroFold (memory : Arm64.Memory) : Nat → BitVec 64 → BitVec 64 → BitVec 64
  | 0, _, acc => acc
  | n + 1, p, acc => zeroFold memory n (p + 8#64) (acc ||| memory.read64 p)

def zeroLoopEvents (pc sp : Address) : Nat → Address → List InstructionObservation
  | 0, _ => []
  | n + 1, ptr => zeroEvents pc sp ptr (n == 0) ++ zeroLoopEvents pc sp n (ptr + 8#64)

def scanBeforeBranch : List Instr := zeroPrefix ++ [decrement]

theorem zero_code :
    checkStraightLine wrapperImage 216 scanBeforeBranch = true ∧
      decodeAt wrapperImage 228 = some (repeatLoop (-12#64)) := by decide +kernel

private theorem linked_step {base : Address} {s : State}
    (pc : s.pc = base + 216#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (rd : s.mem.canRead (s.readReg64 .x13) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents checkZero s) (runDecoded checkZero s) := by
  let mid := runDecoded scanBeforeBranch s
  have setup : mid = execute decrement (zeroScanned s) := by
    unfold mid scanBeforeBranch
    rw [run_append, zero_prefix_state s rd]
    rfl
  have awake : mid.status = .Running := by rw [setup, decrement_state]; exact live
  have atBranch : mid.pc = base + 228#64 := by
    rw [setup, decrement_state]
    change s.pc + 8#64 + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨trace, replay⟩ := fragment_replay zero_code.1 pc loaded awake
  have path : LinkedExecution (imageAt base) s trace mid :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted zero_code.1)
  have branch := branch_at true Reg.x16 (-12#64) atBranch (by decide : 228 < 2^64)
    awake (path.keeps_code loaded) zero_code.2
  change LinkedExecution (imageAt base) mid [instructionObservation (repeatLoop (-12#64)) mid]
    (execute (repeatLoop (-12#64)) mid) at branch
  have code : checkZero = scanBeforeBranch ++ [repeatLoop (-12#64)] := by decide +kernel
  rw [code, run_append, decodedEvents_append, ← replay.decoded_events]
  exact path.append branch

structure ZeroScanned {base : Address} (n : Nat) (s : State) : Prop where
  path : LinkedExecution (imageAt base) s
    (zeroLoopEvents s.pc s.sp n (s.readReg64 .x13)) (runDecoded (scanZero n) s)
  memory : (runDecoded (scanZero n) s).mem = s.mem
  sp : (runDecoded (scanZero n) s).sp = s.sp
  live : (runDecoded (scanZero n) s).status = s.status
  ptr : (runDecoded (scanZero n) s).readReg64 .x13 = s.readReg64 .x13 + BitVec.ofNat 64 (8 * n)
  cmp : (runDecoded (scanZero n) s).readReg64 .x15 =
    zeroFold s.mem n (s.readReg64 .x13) (s.readReg64 .x15)
  counter : (runDecoded (scanZero n) s).readReg64 .x16 = 0#64
  pc : (runDecoded (scanZero n) s).pc = s.pc + if n = 0 then 0#64 else 16#64

theorem zero_loop {base : Address} (n : Nat) (s : State)
    (pc : s.pc = base + 216#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (small : n < 2^64)
    (counter : s.readReg64 .x16 = BitVec.ofNat 64 n)
    (read : readableWords s.mem n (s.readReg64 .x13)) :
    ZeroScanned (base := base) n s := by
  induction n generalizing s with
  | zero => exact ⟨.nil s live, rfl, rfl, rfl, by simp [scanZero, runDecoded], rfl, counter,
      by simp [scanZero, runDecoded]⟩
  | succ n ih =>
    obtain ⟨here, later⟩ := read
    let t := runDecoded checkZero s
    have effect := zero_step s here
    have path := linked_step pc loaded live here
    have memory : t.mem = s.mem := by rw [show t = _ from effect]; rfl
    have sp : t.sp = s.sp := by rw [show t = _ from effect]; rfl
    have active : t.status = s.status := by rw [show t = _ from effect]; rfl
    have ptr : t.readReg64 .x13 = s.readReg64 .x13 + 8#64 := by rw [show t = _ from effect]; rfl
    have seen : t.readReg64 .x15 = s.readReg64 .x15 ||| s.mem.read64 (s.readReg64 .x13) := by
      rw [show t = _ from effect]; rfl
    have next : t.readReg64 .x16 = BitVec.ofNat 64 n := by
      rw [show t = _ from effect]
      change s.readReg64 .x16 - 1#64 = _
      rw [counter, BitVec.ofNat_add]
      bv_omega
    have last : s.readReg64 .x16 = 1#64 ↔ n = 0 := by
      rw [counter]
      constructor
      · intro h
        have value := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at value
        omega
      · rintro rfl; rfl
    have final : (s.readReg64 .x16 == 1#64) = (n == 0) :=
      Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (last.mp (beq_iff_eq.mp h)),
        fun h => beq_iff_eq.mpr (last.mpr (beq_iff_eq.mp h))⟩
    rw [zero_trace s here, final] at path
    by_cases done : n = 0
    · subst n
      have endPC : t.pc = s.pc + 16#64 := by rw [show t = _ from effect]; exact if_pos (last.mpr rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [scanZero, zeroLoopEvents, List.append_nil, zeroFold] <;>
        first | exact path | exact memory | exact sp | exact active | exact ptr |
          exact seen | exact next | exact endPC
    · have back : t.pc = s.pc := by rw [show t = _ from effect]; exact if_neg (fun h => done (last.mp h))
      have rest := ih t (back.trans pc) (path.keeps_code loaded) (active.trans live)
        (by omega) next (by rwa [memory, ptr])
      have run : runDecoded (scanZero (n + 1)) s = runDecoded (scanZero n) t := by
        rw [scanZero, run_append]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [run]
      · have tailPath := rest.path
        rw [back, sp, ptr] at tailPath
        rw [zeroLoopEvents]
        exact path.append tailPath
      · exact rest.memory.trans memory
      · exact rest.sp.trans sp
      · exact rest.live.trans active
      · rw [rest.ptr, ptr, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm 8#64]
      · rw [rest.cmp, memory, ptr, seen]
        rfl
      · exact rest.counter
      · rw [rest.pc, back, if_neg done, if_neg (Nat.succ_ne_zero _)]

theorem zero_fold (m : Arm64.Memory) (p : Address) :
    zeroFold m 6 p 0#64 = 0#64 ↔ (readWords m p).value = 0 := by
  let z : Crypto.BlsFpNeg.Words := ⟨0,0,0,0,0,0⟩
  have same : zeroFold m 6 p 0#64 = BlsFpSqrt.differences (readWords m p) z := by
    simp [zeroFold, BlsFpSqrt.differences, z, readWords, BitVec.add_assoc]
  rw [same, BlsFpSqrt.differences_zero]
  rfl

end Crypto.BlsFp2Sqrt.ARM64
