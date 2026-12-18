import Proofs.BlsMillerAdd.ARMCopy
import Proofs.BlsMillerAdd.ARMFrameTrace
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1850000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.BlsMiller.ARM64 (Path Trace replay_main)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairEvents pair_events)
open Crypto.BlsG2Double.ARM64 (observed)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

structure Loop (s : State) (total : Nat) : Prop where
  valid : CopyReady s (pairSource s) (pairTarget s) total
  positive : 0 < total
  short : total ≤ 18
  count : s.readReg64 .x13 = BitVec.ofNat 64 total

variable {s t : State} {total n : Nat}

theorem Loop.step (a : Loop s total) (h : n ≤ total) : Copied s (copied s n) total n :=
  copy_prefix s total a.positive a.short a.count a.valid.outputValid a.valid.sourceValid
    (.inr a.valid.separated) a.valid.reads a.valid.writes n h

theorem Loop.grant (a : Loop s total) (h : n < total) :
    let mid := copied s n
    WordGrants mid.mem (pairSource mid) (pairTarget mid) 2 := by
  dsimp only
  let mid := copied s n
  have old := a.step h.le
  have readable := a.valid.reads
  have writable := a.valid.writes
  have lo : 8 * (2 * n) = 16 * n := by omega
  have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
  have fitLow : 2 * n < 2 * total := by omega
  have fitHigh : 2 * n + 1 < 2 * total := by omega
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
  intro i fit
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl
  · simpa only [Nat.mul_zero,BitVec.add_zero] using And.intro rl wl
  · exact ⟨rh,wh⟩

theorem cycle_trace (s : State) (h : WordGrants s.mem (pairSource s) (pairTarget s) 2) :
    decodedEvents copyCycle s =
      pairEvents s.pc s.sp (pairSource s) (pairTarget s) ++
        [⟨s.pc + 8#64,s.pc + 12#64,s.sp,s.sp,[]⟩,
         ⟨s.pc + 12#64,(runDecoded copyCycle s).pc,s.sp,s.sp,[]⟩] := by
  obtain ⟨rl,wl⟩ := h 0 (by decide)
  obtain ⟨rh,wh⟩ := h 1 (by decide)
  change s.mem.canRead (pairSource s + 0#64) 8 = true at rl
  change s.mem.canWrite (pairTarget s + 0#64) 8 = true at wl
  rw [BitVec.add_zero] at rl wl
  have pair := copy_pair s rl rh wl wh
  have step := pair_step s rl rh wl wh
  have first : decodedEvents copyPair s = pairEvents s.pc s.sp (pairSource s) (pairTarget s) :=
    pair_events s h
  let u := runDecoded copyPair s
  have pc : u.pc = s.pc + 8#64 := pair.2.2.2.1
  have sp : u.sp = s.sp := pair.2.2.2.2.2.1
  have last : (runDecoded copyCycle s).sp = s.sp := step.2.2.2.2.2.1
  rw [copyCycle,decodedEvents_append,first]
  change _ ++ [InstructionObservation.mk u.pc (u.pc+4#64) u.sp u.sp [],
    InstructionObservation.mk (u.pc+4#64) (runDecoded copyCycle s).pc u.sp (runDecoded copyCycle s).sp []] = _
  rw [pc,sp,last,BitVec.add_assoc]
  rfl

def loopEvents (s : State) : Nat → Trace
  | 0 => []
  | n + 1 => loopEvents s n ++ decodedEvents copyCycle (copied s n)

theorem loop_length (s : State) (n : Nat) : (loopEvents s n).length = n * copyCycle.length := by
  induction n with
  | zero => simp [loopEvents]
  | succ n ih => rw [loopEvents,List.length_append,ih,HMACSHA256.ARM64.decodedEvents_length,Nat.succ_mul]

theorem Loop.path {base : Word} {off : Nat} (a : Loop s total)
    (code : checkStraightLine program off copyCycle = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) (h : n ≤ total) :
    Path true base s (loopEvents s n) (copied s n) ∧ RegisterFrame platform s (copied s n) := by
  induction n with
  | zero => exact ⟨.nil _ live,.refl _ _⟩
  | succ n ih =>
    obtain ⟨path,frame⟩ := ih (by omega)
    have here : (copied s n).pc = base + BitVec.ofNat 64 off := by
      rw [(a.step (n := n) (by omega)).pc,if_neg (by omega),pc]
    have running := (a.step h).live.trans live
    obtain ⟨_,r⟩ := fragment_replay (bytes := Image.arm64Instructions) code here
      (path.keeps_code loaded) running
    have next := replay_main (k := true) (base := base) r (checkStraightLine_permitted code)
    rw [observed r] at next
    exact ⟨path.append next,frame.trans (decoded_register_frame platform copyCycle _ (by decide +kernel))⟩

theorem Loop.public (a : Loop s total) (b : Loop t total)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (src : pairSource s = pairSource t) (dst : pairTarget s = pairTarget t) (h : n ≤ total) :
    loopEvents s n = loopEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have x := a.step (n := n) (by omega)
    have y := b.step (n := n) (by omega)
    have last : (runDecoded copyCycle (copied s n)).pc = (runDecoded copyCycle (copied t n)).pc :=
      (a.step h).pc.trans ((by rw [pc] : (if n+1 = total then s.pc + 16#64 else s.pc) =
        (if n+1 = total then t.pc + 16#64 else t.pc)).trans (b.step h).pc.symm)
    rw [loopEvents,loopEvents,ih (by omega),cycle_trace _ (a.grant (n := n) (by omega)),
      cycle_trace _ (b.grant (n := n) (by omega)),last,x.pc,y.pc,x.stack,y.stack,
      x.source,y.source,x.target,y.target,src,dst,pc,sp]

#print axioms Loop.step
#print axioms Loop.grant
#print axioms cycle_trace
#print axioms loop_length
#print axioms Loop.path
#print axioms Loop.public

end Crypto.BlsMillerAdd.ARM64
