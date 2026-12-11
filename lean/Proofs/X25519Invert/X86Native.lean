import Proofs.X25519Invert.X86NativeExecution

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents writes nthWord)
open Crypto.Poly1305.X86_64 (callerStack callerEnter entered_caller_state caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register restored_live savedBase savedOffset)

attribute [local irreducible] execute

attribute [local irreducible] runLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 90000 in
theorem native_inverts {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base) (wake : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (table : TableRights base a) (r : EntryRegions a s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (readOnly : ∀ p, (returnSlot s).Contains p → ¬a.writable p) :
    LinkedReplay base a s (boundaryEvents s) (boundary s) ∧ NativeResult s (boundary s) := by
  have entered := entry_replay s pc wake code rights r
  have ran := native_execution s pc wake code rights table r link readOnly
  let head := entryHead s
  let middle := loopEnd s
  have codeAt := entered.path.keeps_images code rights table
  have grants := loop_grants r entered.stack entered.source
  obtain ⟨input, one⟩ := entry_value r wake
  have initial : EthLib.Base.ByteOrder.ofLE (accumulator head).bytes =
      representativeRounds (EthLib.Base.ByteOrder.ofLE (inputWords s).bytes) 0 (exponent / 2^255) := one
  have chain := loop_value head 254 (by decide) entered.start entered.counter entered.live codeAt rights table grants
    (entry_input_apart r wake) input initial
  have value : EthLib.Base.ByteOrder.ofLE (accumulator middle).bytes = representative (inputWords s).bytes := chain
  have unchanged (p : Val) (inside : OutsideLoop (callerStack s 72#64) p) :
      (Crypto.X86_64.byteView middle.mem).cells p = (Crypto.X86_64.byteView head.mem).cells p :=
    let headOutside : OutsideLoop (head.regs.get .rsp) p := entered.stack.symm ▸ inside
    loop_keeps_cell head 254 (by decide) entered.start entered.counter entered.live codeAt rights table grants p headOutside
  have status := loop_status head 254 (by decide) entered.start entered.counter entered.live codeAt rights table grants
  exact ⟨ran.path, result_after_return r wake ran.stack ran.dest ran.live unchanged value status link ran.link ran.path.keeps_platform⟩

end Crypto.X25519.Invert.X86_64
