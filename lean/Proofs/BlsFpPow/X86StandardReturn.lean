import Proofs.BlsFpPow.X86StandardOutput

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.BlsFpPow.X86_64 (localStack word_access)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (ReadSame read_word_eq)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction releaseFrame release_step
  restoredState return_run restored_stack_and_link restored_register restored_live frame_saved_word frame_saved_memory savedBase
  savedOffset)
open Crypto.X86_64 (savedReg platformState)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)

theorem return_site (accelerated : Bool) : checkedFragment accelerated 744 (returnCode 824#64 7) = true := by
  cases accelerated <;> decide +kernel

private theorem saved_word {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (m : Mem) (saved : SavedIntact c.cpu m) (i : Fin 6) :
    m.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have fits : savedOffset i + 8 ≤ (savedArea c.cpu).bytes := by
    change 8 * (5 - i.val) + 8 ≤ 48
    omega
  have same := read_word_eq saved (saved_area_valid c) (savedOffset i) fits
  rw [saved_base] at same
  exact same.trans (by simpa only [frame_saved_memory] using frame_saved_word .entry c.cpu i)

theorem return_word {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (m : Mem)
    (same : ReadSame m c.cpu.mem (returnArea c.cpu)) :
    m.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  have read := read_word_eq same c.savedReturn.extent 0 (by change 8 ≤ 8; decide)
  simpa only [returnArea, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read

private theorem saved_address {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (sp : s.regs.get .rsp = localStack c.cpu) : s.regs.get .rsp + 824#64 = savedBase c.cpu := by
  rw [drop_workspace c sp, ← saved_base]
  rfl

theorem return_address {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (sp : s.regs.get .rsp = localStack c.cpu) : s.regs.get .rsp + 824#64 + 48#64 = c.cpu.regs.get .rsp := by
  rw [saved_address c sp]
  exact BitVec.sub_add_cancel _ _

set_option maxRecDepth 16000 in
private theorem return_grants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (live : s.ms = none) (sp : s.regs.get .rsp = localStack c.cpu) :
    DataGrants c.authority (returnCode 824#64 7) s := by
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change DataGrants c.authority (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 824#64), 7⟩ s)
  rw [release_step _ _ _ live]
  have stack : (releaseFrame s 824#64 7).regs.get .rsp = (frame c.cpu).base + BitVec.ofNat 64 888 := by
    rw [releaseFrame, Regs.get_set_same]
    exact drop_workspace c sp
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  apply restore_grants returnSlots (frame c.cpu).base 888 (releaseFrame s 824#64 7) live stack safe (by decide)
  intro j lo aligned hi
  by_cases inFrame : j + 8 ≤ 936
  · exact word_access _ _ false _ c.frame_valid inFrame c.stackRead
  · have limit : j + 8 ≤ 944 := hi
    have exactOffset : j = 936 := by omega
    subst j
    have address : (frame c.cpu).base + BitVec.ofNat 64 936 = (returnArea c.cpu).base := by
      change c.cpu.regs.get .rsp - 936#64 + 936#64 = c.cpu.regs.get .rsp
      exact BitVec.sub_add_cancel _ _
    rw [address]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      word_access (returnArea c.cpu) c.authority false 0 c.savedReturn.extent (by change 8 ≤ 8; decide) c.savedReturn.read

structure Returned (incoming before out : Cpu) : Prop where
  pc : out.rip = incoming.mem.readSize .q (incoming.regs.get .rsp)
  stack : out.regs.get .rsp = incoming.regs.get .rsp + 8#64
  memory : out.mem = before.mem
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = incoming.regs.get (savedReg i)

set_option maxRecDepth 18000 in
theorem finish_call_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (pc : s.rip = base + 744#64) (sp : s.regs.get .rsp = localStack c.cpu) (live : s.ms = none)
    (code : loaded (instructions accelerated) base s) (link : ReadSame s.mem c.cpu.mem (returnArea c.cpu))
    (saved : SavedIntact c.cpu s.mem) :
    WrapperReplay accelerated base c.authority s (publicEvents (returnCode 824#64 7) s) (execute (returnCode 824#64 7) s) ∧
      Returned c.cpu s (execute (returnCode 824#64 7) s) := by
  have address := return_address c sp
  have toCaller : canonical (s.mem.readSize .q (s.regs.get .rsp + 824#64 + 48#64)) = true := by
    rw [address, return_word c _ link]
    exact c.returnTarget
  have effect : execute (returnCode 824#64 7) s = restoredState s 824#64 7 := return_run _ _ _ live toCaller
  have running : (execute (returnCode 824#64 7) s).ms = none := by rw [effect, restored_live]; exact live
  have fetched : checkedFragment accelerated 744 (returnCode 824#64 7) = true := return_site accelerated
  have trace := replay_fragment_events fetched pc code c.wrapperRights (return_grants c live sp) running
  have restored := restored_stack_and_link s 824#64 7
  refine ⟨trace, ⟨?_, ?_, ?_, running, ?_⟩⟩
  · rw [effect, restored.2.1, address, return_word c _ link]
  · rw [effect, restored.1, show (56#64) = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, address]
  · rw [effect, restored.2.2]
  · intro i
    rw [effect, restored_register, saved_address c sp]
    exact saved_word c s.mem saved i

theorem finish_call {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (pc : s.rip = base + 744#64) (sp : s.regs.get .rsp = localStack c.cpu) (live : s.ms = none)
    (code : loaded (instructions accelerated) base s) (link : ReadSame s.mem c.cpu.mem (returnArea c.cpu))
    (saved : SavedIntact c.cpu s.mem) :
    ∃ events, WrapperReplay accelerated base c.authority s events (execute (returnCode 824#64 7) s) ∧
      Returned c.cpu s (execute (returnCode 824#64 7) s) := by
  obtain ⟨path, value⟩ := finish_call_exact c pc sp live code link saved
  exact ⟨_, path, value⟩

end Crypto.BlsFpPow.X86_64.Standard
