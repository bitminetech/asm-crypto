import Proofs.Ed25519PublicKey.RISCV64SHAZeroPadAdmission
import Proofs.SHA512OneShot.RISCV64ZeroPad
import Proofs.SHA512OneShot.RISCV64ZeroPadSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText forwardEven padGuard_exec)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure FinalPadMemory (base : Addr) (s : CPU) (start : Nat) : Prop where
  text : CallerText image base 310 s
  pc : s.pc = base + 62#64
  even : s.pc.toNat % 2 = 0
  fits : start ≤ 128
  first : s.reg 5#5 = BitVec.ofNat 64 start
  stop : s.reg 28#5 = 128#64
  ram : RAMWindow (s.reg 18#5) 128
  writable : ∀ j < 128, s.mem.canWrite (s.reg 18#5 + BitVec.ofNat 64 j) 1 = true

private theorem padStoreEvents (s : CPU) :
    dataEvents seedPadBody s = [.write (s.reg 18#5 + s.reg 5#5) .byte] := by
  simp (config := {decide := true}) [seedPadBody, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

private theorem padKeepsWrite (s : CPU) (n : Nat) (p : Addr) :
    (runSeedZeroPad s n).mem.canWrite p 1 = s.mem.canWrite p 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_grants seedPadCycle (runSeedZeroPad s n) p 1).1.trans ih

set_option maxRecDepth 8192 in
private theorem guard_fromText {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start)
    (n : Nat) (fit : n ≤ 128 - start) (text : CallerText image base 310 (runSeedZeroPad s n)) :
    SegmentAccess seedPadGuardImage [seedPadGuard] (runSeedZeroPad s n) (seedPadGuard.step (runSeedZeroPad s n)) := by
  have view := runZeroPad_result s start 128 n entry.first entry.stop (by have := entry.fits; omega) (by decide)
  have split : image.take 24 ++ seedPadGuardImage ++ image.drop 25 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 24) seedPadGuardImage (image.drop 25) [seedPadGuard]
    (view.pc.trans entry.pc) ((congrArg (fun pc : Addr => pc.toNat % 2) view.pc).trans entry.even)
    (by rw [split]; exact text.loaded) 310 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

private theorem openGuard (s : CPU) (more : s.reg 5#5 < s.reg 28#5) :
    seedPadGuard.step s = s.advance 4 := by
  have test : Crypto.RISCV64.Branch.taken .geu (s.reg 5#5) (s.reg 28#5) = false := by
    unfold Crypto.RISCV64.Branch.taken
    simp [BitVec.ult_eq_decide, BitVec.lt_def.mp more]
  simp [seedPadGuard, Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, test]

set_option maxRecDepth 8192 in
private theorem body_fromText {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start)
    (n : Nat) (fit : n < 128 - start) (text : CallerText image base 310 (seedPadGuard.step (runSeedZeroPad s n))) :
    SegmentAccess seedPadBodyImage seedPadBody (seedPadGuard.step (runSeedZeroPad s n))
      (execute seedPadBody (seedPadGuard.step (runSeedZeroPad s n))) := by
  let mid := runSeedZeroPad s n
  let phase := seedPadGuard.step mid
  have view := runZeroPad_result s start 128 n entry.first entry.stop (by have := entry.fits; omega) (by decide)
  have more : mid.reg 5#5 < mid.reg 28#5 := by
    rw [show mid.reg 5#5 = _ from view.index, show mid.reg 28#5 = _ from view.limit, entry.stop, BitVec.lt_def,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + n < 2 ^ 64)]
    change start + n < 128
    omega
  have taken : phase = mid.advance 4 := openGuard mid more
  have pc : phase.pc = base + 66#64 := by
    rw [taken, Crypto.RISCV64.pc_advance, show mid.pc = _ from view.pc, entry.pc, BitVec.add_assoc]
    rfl
  have even : phase.pc.toNat % 2 = 0 := by
    rw [taken, Crypto.RISCV64.pc_advance, show mid.pc = _ from view.pc]
    exact forwardEven s.pc 4 entry.even (by decide)
  have addr : phase.reg 18#5 + phase.reg 5#5 = s.reg 18#5 + BitVec.ofNat 64 (start + n) := by
    rw [taken, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_advance, show mid.reg 5#5 = _ from view.index,
      show mid.reg 18#5 = _ from view.buffer]
  have mem : phase.mem = mid.mem := by rw [taken, Crypto.RISCV64.memory_advance]
  have grant (a : Access) (h : a ∈ dataEvents seedPadBody phase) :
      a.permitted phase.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [padStoreEvents, addr, List.mem_singleton] at h
    subst a
    have ok : mid.mem.canWrite (s.reg 18#5 + BitVec.ofNat 64 (start + n)) 1 = true :=
      (padKeepsWrite s n _).trans (entry.writable _ (by omega))
    exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one, mem] using ok,
      entry.ram.offset (k := start + n) (size := 1) (by omega) (by decide)⟩
  have split : image.take 25 ++ seedPadBodyImage ++ image.drop 29 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 25) seedPadBodyImage (image.drop 29) seedPadBody
    pc even (by rw [split]; exact text.loaded) 310 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)

set_option maxRecDepth 8192 in
theorem seedZeroPad_keepsText {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start) (n : Nat) (fit : n ≤ 128 - start) :
    CallerText image base 310 (runSeedZeroPad s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have guard := guard_fromText entry n (by omega) before
    have after := before.segment guard (by decide +kernel) (padGuard_exec (runSeedZeroPad s n))
    have body := body_fromText entry n (by omega) after
    exact padCycle_step s n ▸ after.segment body (by decide +kernel) rfl

set_option maxRecDepth 8192 in
def finalZeroPad_fromMemory {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start) : ZeroPadPlacement (128 - start) s := by
  refine ⟨fun i => guard_fromText entry i.val (by have := i.isLt; omega) (seedZeroPad_keepsText entry i.val (by have := i.isLt; omega)), ?_⟩
  intro i
  have before := seedZeroPad_keepsText entry i.val (by have := i.isLt; omega)
  have guard := guard_fromText entry i.val (by have := i.isLt; omega) before
  exact body_fromText entry i.val i.isLt (before.segment guard (by decide +kernel) (padGuard_exec (runSeedZeroPad s i.val)))

end Crypto.SHA512OneShot.RISCV64
