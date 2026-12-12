import Proofs.KzgFrPow.ARMSetup
import Proofs.KzgFrPow.ARMOne
import Proofs.KzgFrInverse.Literals
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Poly1305.ARM64 (run_append fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Mul.ARM64 (movz)

open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.ARM64 (copyPair four_effect copyAt copiedAt copied_at_registers copy_literal)

def afterInput (s : State) : State := runDecoded (copyPair ++ copyPair) (setupState s)
def afterOne (s : State) : State := runDecoded setOne (afterInput s)
def initialized (s : State) : State :=
  let t := afterOne s
  (t.writeReg64 .x21 255#64).setPC (t.pc + 4#64)

structure InputGrants (s : State) : Prop where
  save : SaveGrants s
  inputValid : Region.Valid ⟨s.readReg64 .x0, 32⟩
  inputArea : Region.Valid ⟨powerLocals s + 32#64, 32⟩
  inputSeparate : Region.Disjoint ⟨s.readReg64 .x0, 32⟩ ⟨powerLocals s + 32#64, 32⟩
  inputRead : ReadBlock (frameMem s 96) (s.readReg64 .x0)
  inputWrite : WriteBlock (frameMem s 96) (powerLocals s + 32#64)

structure InitialGrants (s : State) extends InputGrants s : Prop where
  oneValid : Region.Valid ⟨oneAddress s.pc, 32⟩
  oneArea : Region.Valid ⟨powerLocals s, 32⟩
  oneSeparate : Region.Disjoint ⟨oneAddress s.pc, 32⟩ ⟨powerLocals s, 32⟩
  oneRead : ReadBlock (afterInput s).mem (oneAddress s.pc)
  oneWrite : WriteBlock (afterInput s).mem (powerLocals s)
  oneValue : readLimbs (afterInput s).mem (oneAddress s.pc) = oneWords

structure InputState (s t : State) : Prop where
  pc : t.pc = s.pc + 0x40#64
  sp : t.sp = powerLocals s
  status : t.status = s.status
  mem : t.mem = writeLimbs (frameMem s 96) (powerLocals s + 32#64) (readLimbs (frameMem s 96) (s.readReg64 .x0))
  dst : t.readReg64 .x19 = s.readReg64 .x2
  exponent : t.readReg64 .x20 = s.readReg64 .x1

theorem after_input (s : State) (grants : InputGrants s) : InputState s (afterInput s) := by
  rcases setup_state s with ⟨pc, sp, live, mem, source, dest, x19, x20⟩
  have effect := four_effect (setupState s)
    (by rw [source]; exact grants.inputValid) (by rw [dest]; exact grants.inputArea)
    (by rw [source, dest]; exact grants.inputSeparate)
    (by rw [source, mem]; exact grants.inputRead) (by rw [dest, mem]; exact grants.inputWrite)
  rcases effect with ⟨memory, stack, progress, running, dst, exp⟩
  exact ⟨by rw [afterInput, progress, pc, BitVec.add_assoc]; rfl, stack.trans sp, running.trans live,
    by rw [afterInput, memory, dest, mem, source], dst.trans x19, exp.trans x20⟩

structure OneState (s t : State) : Prop where
  pc : t.pc = s.pc + 0x5c#64
  sp : t.sp = powerLocals s
  status : t.status = s.status
  mem : t.mem = writeLimbs (afterInput s).mem (powerLocals s) oneWords
  dst : t.readReg64 .x19 = s.readReg64 .x2
  exponent : t.readReg64 .x20 = s.readReg64 .x1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem after_one (s : State) (grants : InitialGrants s) : OneState s (afterOne s) := by
  let input := afterInput s
  let cursors := assignOne input
  let first := copiedAt cursors 0
  let last := copiedAt first 16
  have b := after_input s grants.toInputGrants
  obtain ⟨src, dst, cursorPC, cursorSP, cursorMem, cursorStatus⟩ := one_pointer input s.pc b.pc
  have cursor_dst : cursors.readReg64 .x19 = input.readReg64 .x19 := by
    simp [cursors, assignOne, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x19]
  have cursor_exponent : cursors.readReg64 .x20 = input.readReg64 .x20 := by
    simp [cursors, assignOne, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x20]
  obtain ⟨copied, put⟩ := copy_literal cursors
    (by rw [src]; exact grants.oneValid) (by rw [dst, b.sp]; exact grants.oneArea)
    (by rw [src, dst, b.sp]; exact grants.oneSeparate)
    (by rw [src, cursorMem]; exact grants.oneRead) (by rw [dst, cursorMem, b.sp]; exact grants.oneWrite)
  have entered : afterOne s = last := by
    rw [afterOne, one_program, run_append, run_append, one_pointer_effect]
    exact copied
  have begin := copied_at_registers cursors 0
  have finish := copied_at_registers first 16
  rw [entered]
  refine ⟨?_, finish.2.2.2.2.2.1.trans (begin.2.2.2.2.2.1.trans (cursorSP.trans b.sp)),
    finish.2.2.2.2.2.2.trans (begin.2.2.2.2.2.2.trans (cursorStatus.trans b.status)), ?_,
    finish.2.2.1.trans (begin.2.2.1.trans (cursor_dst.trans b.dst)),
    finish.2.2.2.1.trans (begin.2.2.2.1.trans (cursor_exponent.trans b.exponent))⟩
  · change (copiedAt first 16).pc = _
    rw [finish.2.2.2.2.1, show first.pc = _ from begin.2.2.2.2.1, cursorPC, b.pc]
    simp only [BitVec.add_assoc]
    rfl
  · rw [show last.mem = _ from put, dst, b.sp, cursorMem, src, grants.oneValue]

theorem set_counter_effect (s : State) :
    runDecoded [movz .x21 255] s = (s.writeReg64 .x21 255#64).setPC (s.pc + 4#64) := rfl

theorem initialization_effect (s : State) (grants : InitialGrants s) :
    runDecoded initializeCode s = initialized s := by
  rw [power_entry_split, run_append, run_append, run_append, setup_effect _ grants.save]
  change runDecoded [movz .x21 255] (afterOne s) = _
  exact set_counter_effect _

theorem initialization_result (s : State) (grants : InitialGrants s) :
    (initialized s).pc = s.pc + 0x60#64 ∧ (initialized s).sp = powerLocals s ∧
      (initialized s).status = s.status ∧ (initialized s).readReg64 .x21 = 255#64 ∧
      (initialized s).readReg64 .x19 = s.readReg64 .x2 ∧
      (initialized s).readReg64 .x20 = s.readReg64 .x1 ∧
      (initialized s).mem = writeLimbs (afterInput s).mem (powerLocals s) oneWords := by
  have h := after_one s grants
  refine ⟨?_, h.sp, h.status, rfl, ?_, ?_, h.mem⟩
  · change (afterOne s).pc + 4#64 = _
    rw [h.pc, BitVec.add_assoc]
    rfl
  · exact (show (initialized s).readReg64 .x19 = (afterOne s).readReg64 .x19 from rfl).trans h.dst
  · exact (show (initialized s).readReg64 .x20 = (afterOne s).readReg64 .x20 from rfl).trans h.exponent

theorem initialization_path {base : Word} (s : State) (grants : InitialGrants s)
    (pc : s.pc = base) (loaded : (imageAt base .power).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base) s events (initialized s) := by
  have effect := initialization_effect s grants
  have stopped : (runDecoded initializeCode s).status = .Running :=
    (congrArg State.status effect).trans ((initialization_result s grants).2.2.1.trans live)
  have atEntry : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, replay⟩ := fragment_replay initialize_fetched atEntry loaded stopped
  rw [effect] at replay
  exact ⟨events, replay_linked (imageAt := imageAt base) (routine := Image.power) replay
    (checkStraightLine_permitted initialize_fetched)⟩

end Crypto.Kzg.FrPow.ARM64
