import Proofs.BlsG1Compress.X86ADXPrefix

namespace Crypto.BlsG1Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def callEvent (child : Callee) (base sp : Val) : Event :=
  (base + BitVec.ofNat 64 child.offset, child.call, [⟨true, sp - 8#64, 8⟩])

private theorem arguments_allowed (child : Callee) (s : Cpu) (a : Authority) : DataGrants a child.arguments s := by
  cases child <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

private theorem call_decoded (child : Callee) : decodeAt child.offset = some child.call := by
  cases child <;> decide +kernel

theorem link_read (child : Callee) {base : Val} (c : Invocation base) {s : Cpu}
    (atCall : Cursor base c.cpu s (child.offset - child.argumentBytes)) :
    (entered child s).mem.readSize .q (stack (entered child s)) = child.resume base := by
  have shape := enter_effect child base s atCall.pc atCall.live (c.childCanonical child)
  rw [stack, shape.stack, shape.memory, read64_write64]

theorem return_link_canonical (child : Callee) {base : Val} (c : Invocation base) :
    canonical (child.resume base) = true :=
  ((c.codeRights .wrapper).code (child.offset + 5) (by cases child <;> decide +kernel)).1

set_option maxRecDepth 21000 in
theorem call_replay {base : Val} (c : Invocation base) (child : Callee) {s : Cpu}
    (atCall : Cursor base c.cpu s (child.offset - child.argumentBytes)) (mapped : loaded x86Instructions base s) :
    LinkedReplay (linked base (affineEntry c.cpu)) c.authority s
      (wrapperEvents child.arguments s ++ [callEvent child base (stack s)]) (entered child s) := by
  have args := prepare_effect child s atCall.live
  have code := c.codeRights .wrapper
  obtain ⟨seen, run, _, exactEvents⟩ := wrapper_replay (argument_fragments child) atCall.pc mapped code
    (arguments_allowed child s c.authority) args.live
  have leadImage := run.keeps_code code mapped
  have fits : child.offset - child.argumentBytes + child.argumentBytes = child.offset := by cases child <;> decide
  have actualPC : (prepared child s).rip = base + BitVec.ofNat 64 child.offset := by
    rw [args.pc, atCall.pc, BitVec.add_assoc, ← BitVec.ofNat_add, fits]
  have fetch := fetch_loaded leadImage actualPC (by cases child <;> decide) (call_decoded child)
  have grants : PermittedAccesses c.authority (prepared child s) child.call (callEvent child base (stack s)).2.2 := by
    constructor
    · rintro _ ⟨i, inside, rfl⟩
      have small : i < 5 := inside
      rw [actualPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply code.code
      have offset : child.offset ≤ 121 := by cases child <;> decide
      change child.offset + i < 160
      omega
    · rintro a hit p ⟨i, inside, rfl⟩
      obtain rfl := List.mem_singleton.mp hit
      change i < 8 at inside
      change canonical (stack s - 8#64 + BitVec.ofNat 64 i) = true ∧
        c.authority.writable (stack s - 8#64 + BitVec.ofNat 64 i)
      have dst : stack s - 8#64 = (nestedLink c.cpu).base := by
        rw [nested_link_eq, atCall.stack, BitVec.sub_sub]
        rfl
      rw [dst]
      apply c.writeFrame
      exact Crypto.HMACSHA256.regionSlice_inside _ 1208 8 (frame_valid c) (by change 1208 + 8 ≤ 1384; decide) _
        (caller_region_contains_offset _ (Crypto.HMACSHA256.regionSlice_valid _ 1208 8 (frame_valid c) (by change 1208 + 8 ≤ 1384; decide)) _ inside)
  have observed : wrapperAccesses (prepared child s) child.call = some (callEvent child base (stack s)).2.2 := by
    change some ([⟨true, (prepared child s).regs.get .rsp - 8#64, 8⟩] : List DataAccess) = _
    rw [args.stack]
    rfl
  have call : LinkedReplay (family base) c.authority (prepared child s)
      [callEvent child base (stack s)] (entered child s) := by
    unfold callEvent entered
    rw [← actualPC]
    exact LinkedReplay.step (family := family base) (r := ()) args.live fetch
      (.call _) observed grants (.nil _)
  rw [exactEvents] at run
  exact lift_wrapper (run.append call)

end Crypto.BlsG1Compress.X86_64.ADX
