import Proofs.BlsFpPow.ARMTableLoop
import Proofs.BlsFpPow.ARMExponent

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure Scanned {base : Word} (c : Invocation base) (s : State) : Prop where
  scan : ∃ start : State, ScanResult base start s c.exponentWords.value 96
  frame : SeedFrame c s
  entries : ∀ i : Fin 16, (readWords s.mem (slot c.cpu (tableSlot i)).base).value = tableValue c i.val

theorem enter_scan {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ Scanned c out := by
  obtain ⟨s, start, built, table⟩ := precomputed c
  let ready := execute startScan s
  have atStart : s.pc = base + 148#64 := by simpa using table.pc
  have active : ready.status = .Running := table.frame.active
  have frameMem : ready.mem = s.mem := rfl
  have frameStack : ready.sp = s.sp := rfl
  have readyPC : ready.pc = base + 152#64 := by
    change s.pc + 4#64 = _
    rw [atStart, BitVec.add_assoc]
    rfl
  have kept (r : BitVec 5) (neq : r ≠ 21#5) : ready.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    unfold ready
    rw [begin_scan]
    simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x21, neq]
  have index : ready.readReg64 .x21 = BitVec.ofNat 64 95 := by
    unfold ready
    rw [begin_scan]
    rfl
  have cross : Checked 148 [startScan] := by decide +kernel
  obtain ⟨_, _, entered⟩ := wrapper_fragment cross atStart (built.keeps_code c.wrapperLoaded) active
  have linked := built.append entered
  have encoded := (exponent_available c table.frame).keep frameMem (kept 20#5 (by decide))
  obtain ⟨out, rest, run, scanned⟩ := scan_leading base ready c.exponentWords.value 95 (by decide)
    readyPC active (linked.keeps_code c.wrapperLoaded) index encoded
  have done := linked.append run
  have memory : out.mem = s.mem := scanned.memory.trans frameMem
  refine ⟨out, _, done, ⟨⟨ready, scanned⟩, ⟨table.frame.working.move memory (scanned.stack.trans frameStack),
    table.frame.saved.same memory, scanned.status.trans active, ?_, ?_⟩, ?_⟩⟩
  · exact scanned.destination.trans ((kept 19#5 (by decide)).trans table.frame.destination)
  · exact scanned.exponent.trans ((kept 20#5 (by decide)).trans table.frame.exponent)
  · intro i
    rw [memory]
    exact table.entries i i.isLt

end Crypto.BlsFpPow.ARM64
