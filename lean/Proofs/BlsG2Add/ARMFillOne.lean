import Proofs.BlsFp12Conjugate.ARMCopy
import Proofs.BlsG2Add.ARMSelectCode
import Proofs.BlsG2Add.ARMResources
import Proofs.BlsG1Double.Output

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget Copied copy_pair)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside)

set_option maxRecDepth 10000 in
theorem copy_prefix (s : Arm64.State) (bound : Nat)
    (d : (copiedRegion (pairTarget s) (2 * bound)).Valid) (r : (copiedRegion (pairSource s) (2 * bound)).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) (2 * bound)).Disjoint (copiedRegion (pairSource s) (2 * bound)))
    (readable : ∀ i : Fin (2 * bound), s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin (2 * bound), s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ bound) :
    Copied s (runDecoded (List.replicate n BlsFp12Conjugate.ARM64.copyPair).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runDecoded], by simp [runDecoded], by simp [runDecoded], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := runDecoded (List.replicate n BlsFp12Conjugate.ARM64.copyPair).flatten s
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 2 * bound := by omega
    have fitHigh : 2 * n + 1 < 2 * bound := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩
    obtain ⟨memory, src, dst, pc, live, stack, dstSaved, srcSaved⟩ := copy_pair mid rl rh wl wh
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, run_append]
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      dstSaved.trans old.dstSaved, srcSaved.trans old.srcSaved⟩
    · rw [memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) (2 * bound) d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) (2 * bound) d r shares
        (by omega) fitHigh
      rw [← lo] at hi
      rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc] at high
      rw [low, high]
      have width : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      simp only [copyWords, writeWords]
      have address (a : Word) : a + BitVec.ofNat 64 (8 * (2 * n + 1)) =
          a + BitVec.ofNat 64 (8 * (2 * n)) + 8#64 := by
        rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [← address (pairTarget s), ← address (pairSource s)]
      rfl
    · rw [pc, old.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

structure CopyArguments (before after : State) (source destination width : Word) : Prop where
  source : pairSource after = source
  target : pairTarget after = destination
  memory : after.mem = before.mem
  pc : after.pc = before.pc + width
  stack : after.sp = before.sp
  live : after.status = before.status

structure CopyReady (s : State) (source output : Word) (pairs : Nat) : Prop where
  sourceValid : (copiedRegion source (2*pairs)).Valid
  outputValid : (copiedRegion output (2*pairs)).Valid
  separated : (copiedRegion output (2*pairs)).Disjoint (copiedRegion source (2*pairs))
  reads : ∀ i : Fin (2*pairs), s.mem.canRead (source + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writes : ∀ i : Fin (2*pairs), s.mem.canWrite (output + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure CopyDone (s out : State) (source output : Word) (pairs : Nat) (width : Word) : Prop where
  memory : out.mem = copyWords s.mem output source (2*pairs)
  outside : ∀ p, ¬(copiedRegion output (2*pairs)).Contains p → out.mem.cells p = s.mem.cells p
  pc : out.pc = s.pc + width
  stack : out.sp = s.sp
  live : out.status = s.status

theorem copy_effect {s initial : State} {source output width : Word} {pairs : Nat}
    (setup : CopyArguments s initial source output width) (ready : CopyReady s source output pairs) :
    CopyDone s (runDecoded (List.replicate pairs BlsFp12Conjugate.ARM64.copyPair).flatten initial) source output pairs
      (width + BitVec.ofNat 64 (8*pairs)) := by
  have facts := copy_prefix initial pairs
    (by rw [setup.target]; exact ready.outputValid)
    (by rw [setup.source]; exact ready.sourceValid)
    (.inr (by rw [setup.target, setup.source]; exact ready.separated))
    (fun i => by rw [setup.memory, setup.source]; exact ready.reads i)
    (fun i => by rw [setup.memory, setup.target]; exact ready.writes i)
    pairs (Nat.le_refl _)
  have memory := facts.memory
  rw [setup.memory, setup.source, setup.target] at memory
  refine ⟨memory, ?_, ?_, facts.stack.trans setup.stack, facts.live.trans setup.live⟩
  · intro p outside
    rw [memory]
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _ ready.outputValid p outside)
  · rw [facts.pc, setup.pc, BitVec.add_assoc]

private theorem one_args (s : State) (base : Word) (site : Nat) (target : BitVec 12)
    (pc : s.pc = base + BitVec.ofNat 64 site) :
    CopyArguments s (runDecoded (fillOneArguments site target) s)
      (oneRegion base).base (s.readReg64 .x26 + target.zeroExtend 64) 12 := by
  have table : BitVec.ofNat 64 site + BitVec.ofInt 64 (arm64MontgomeryOneDelta - 56 - site) + 56#64 =
      BitVec.ofInt 64 arm64MontgomeryOneDelta := by
    rw [← BitVec.ofInt_natCast,← BitVec.ofInt_add,← show BitVec.ofInt 64 56 = 56#64 by rfl,← BitVec.ofInt_add]
    congr 1
    omega
  constructor <;>
    simp (config := {decide := true}) [fillOneArguments, oneRegion, pairSource, pairTarget, runDecoded, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg,
      State.writeReg64, State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, pc, BitVec.add_assoc, addWithCarry64_add]
  rw [← BitVec.add_assoc (BitVec.ofNat 64 site) _ (56#64), table]

theorem write_one (s : State) (base : Word) (site : Nat) (target : BitVec 12)
    (pc : s.pc = base + BitVec.ofNat 64 site)
    (ready : CopyReady s (oneRegion base).base (s.readReg64 .x26 + target.zeroExtend 64) 3) :
    CopyDone s (runDecoded (fillOne site target) s)
      (oneRegion base).base (s.readReg64 .x26 + target.zeroExtend 64) 3 36 := by
  rw [fillOne, run_append]
  exact copy_effect (one_args s base site target pc) ready

end Crypto.BlsG2Add.ARM64
