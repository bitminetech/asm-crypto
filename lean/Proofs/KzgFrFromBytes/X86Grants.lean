import Proofs.KzgFrFromBytes.X86TraceCompare
import Proofs.KzgFrFromBytes.X86Return

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move)
open Crypto.HMACSHA256.X86_64 (move_reg lea_stack)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromDigest.X86_64 (observe grants_of_observes fromAddresses slot tailEvents wideStack stack locals prologue decodeWord nestedEntry)

private theorem window {authority : Authority} {r : Region} {write : Bool}
    (valid : r.Valid) (allowed : ∀ p, r.Contains p →
      canonical p = true ∧ (if write then authority.writable p else authority.readable p))
    (off width : Nat) (within : off + width ≤ r.bytes) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted authority ⟨write, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨i, hi, rfl⟩
  change i < width at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allowed _ (caller_region_contains_offset _ valid _ (by omega))

private theorem write_valid {base : Val} (c : Invocation base) : (ownedStack c.cpu).Valid := by
  have full := c.stackValid
  change (wideStack c.cpu).base.toNat + 136 ≤ 2 ^ 64
  change (wideStack c.cpu).base.toNat + 144 ≤ 2 ^ 64 at full
  omega

theorem stack_read {base : Val} (c : Invocation base) (off width : Nat) (within : off + width ≤ 144) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨false, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window (write := false) c.stackValid c.serialStackRead off width within

theorem stack_write {base : Val} (c : Invocation base) (off width : Nat) (within : off + width ≤ 136) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window (write := true) (write_valid c) c.serialStackWrite off width within

private theorem stack_at (s : Cpu) (off : Nat) (fits : off ≤ 136) :
    stack s - BitVec.ofNat 64 off = (wideStack s).base + BitVec.ofNat 64 (136 - off) := by
  change stack s - BitVec.ofNat 64 off = (stack s - 136#64) + BitVec.ofNat 64 (136 - off)
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 136 off (by omega) fits]
  bv_omega


theorem Invocation.wrapperCode {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.serialAuthority :=
  ⟨fun j inside => c.serialCode _ (caller_region_contains_offset _ c.codeValid _ inside), c.codeReadOnly⟩

theorem Invocation.calleeCode {base : Val} (c : Invocation base) :
    CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.serialAuthority :=
  ⟨fun j inside => c.serialCallee _ (caller_region_contains_offset _ c.calleeValid _ inside), c.codeReadOnly⟩

private theorem input_read {base : Val} (c : Invocation base) (off : Nat) (within : off + 8 ≤ 32) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority
      ⟨false, c.cpu.regs.get .rdi + BitVec.ofNat 64 off, 8⟩ :=
  window (write := false) c.inputValid c.serialInput off 8 within

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem Invocation.entry_grants {base : Val} (c : Invocation base) :
    DataGrants c.serialAuthority (beforeTest ++ [test]) c.cpu := by
  apply grants_of_observes (observe_decision c)
  intro e member access part ptr hit
  have localWrite (off : Nat) (fits : off + 8 ≤ 32) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨true, stack c.cpu - 88#64 + BitVec.ofNat 64 off, 8⟩ := by
    rw [show stack c.cpu - 88#64 = (wideStack c.cpu).base + 48#64 from stack_at _ 88 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_write c (48 + off) 8 (by omega)
  have save (off : Nat) (fits : 8 ≤ off) (inside : off ≤ 136) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨true, stack c.cpu - BitVec.ofNat 64 off, 8⟩ := by
    rw [stack_at c.cpu off inside]
    exact stack_write c (136 - off) 8 (by omega)
  have localRead (off : Nat) (fits : off + 8 ≤ 32) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨false, stack c.cpu - 88#64 + BitVec.ofNat 64 off, 8⟩ := by
    rw [show stack c.cpu - 88#64 = (wideStack c.cpu).base + 48#64 from stack_at _ 88 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_read c (48 + off) 8 (by omega)
  have constantRead (off : Nat) (fits : off + 8 ≤ 40) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.serialAuthority ⟨false, modulusAddress base + BitVec.ofNat 64 off, 8⟩ := by
    rw [← constants_address]
    exact window (write := false) c.constantsValid c.serialConstants off 8 fits
  simp only [decisionEvents, inputEvents, operandEvents, literalOperations, Crypto.HMACSHA256.X86_64.saveEvents, Crypto.HMACSHA256.X86_64.saveSlots,
    compareEvents, compareLimbs, compareWord, decodeWord, fromAddresses, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst e
  all_goals simp only [slot, List.mem_singleton, List.not_mem_nil] at part
  all_goals subst access
  all_goals try simp only [BitVec.sub_sub, BitVec.add_zero] at hit
  · exact save 8 (by decide) (by decide) ptr hit
  · exact save 16 (by decide) (by decide) ptr hit
  · exact save 24 (by decide) (by decide) ptr hit
  · exact save 32 (by decide) (by decide) ptr hit
  · exact save 40 (by decide) (by decide) ptr hit
  · exact save 48 (by decide) (by decide) ptr hit
  · exact input_read c 24 (by decide) ptr hit
  · exact localWrite 0 (by decide) ptr (by simpa using hit)
  · exact input_read c 16 (by decide) ptr hit
  · exact localWrite 8 (by decide) ptr hit
  · exact input_read c 8 (by decide) ptr hit
  · exact localWrite 16 (by decide) ptr hit
  · exact input_read c 0 (by decide) ptr (by simpa using hit)
  · exact localWrite 24 (by decide) ptr hit
  · exact localRead 0 (by decide) ptr (by simpa using hit)
  · exact constantRead 0 (by decide) ptr (by simpa using hit)
  · exact localRead 8 (by decide) ptr hit
  · exact constantRead 8 (by decide) ptr hit
  · exact localRead 16 (by decide) ptr hit
  · exact constantRead 16 (by decide) ptr hit
  · exact localRead 24 (by decide) ptr hit
  · exact constantRead 24 (by decide) ptr hit

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem return_grants {base : Val} (c : Invocation base) (s : Cpu) (code : Val) (live : s.ms = none)
    (fit : Value.trunc .d code = code) (sp : s.regs.get .rsp = locals c.cpu) :
    DataGrants c.serialAuthority (tail code) s := by
  apply grants_of_observes (observe_parser_tail s code fit live)
  intro e member access part ptr hit
  simp only [parserTailEvents, tailEvents, FrFromDigest.X86_64.afterCall,
    Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots,
    fromAddresses, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h <;> subst e
  all_goals simp only [slot, List.mem_singleton, List.not_mem_nil] at part
  all_goals subst access
  all_goals
    rw [sp, show locals c.cpu = (wideStack c.cpu).base + 48#64 from stack_at c.cpu 88 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add] at hit
    exact stack_read c _ _ (by decide) _ hit

theorem Invocation.mul_grants {base : Val} (c : Invocation base) (ready : CallReady c) :
    Crypto.Kzg.FrMul.X86_64.CallGrants c.serialAuthority (multiplyBase base) (called c.cpu) := by
  constructor
  · intro off width fits
    have pos : locals c.cpu = (wideStack c.cpu).base + 48#64 := stack_at c.cpu 88 (by decide)
    rw [ready.left, pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_read c (48 + off) width (by omega)
  · intro off width fits
    rw [ready.right]
    exact window (write := false) c.radixValid c.serialRadix off width fits
  · intro off width fits
    rw [ready.destination]
    exact window (write := true) c.outputValid c.serialOutput off width fits
  · intro off fits
    rw [ready.saved_base]
    exact stack_read c off 8 (by omega)
  · intro off fits
    rw [ready.saved_base]
    exact stack_write c off 8 (by omega)
  · rw [ready.stack, show nestedEntry c.cpu = (wideStack c.cpu).base + 40#64 from stack_at c.cpu 96 (by decide)]
    exact stack_read c 40 8 (by decide)
  · intro off width atLeast fits
    have room : off - Crypto.Kzg.FrMul.x86ModulusOffset + width ≤ 40 := by omega
    have grant := window (write := false) c.constantsValid c.serialConstants _ _ room
    simpa only [constantsRegion, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le atLeast] using grant


def setupEvents (pc : Val) : List Event := fromAddresses validSetup pc [[], [], []]

theorem setup_observes (s : Cpu) (live : s.ms = none) : observe validSetup s = some (setupEvents s.rip) := by
  let u : Cpu := {s with regs := s.regs.set .rdi (s.regs.get .rsp + 0#64), rip := s.rip + 4#64}
  let v : Cpu := {u with regs := u.regs.set .rsi (u.rip + BitVec.ofNat 64
    (7 + (x86R2Offset - (x86CallOffset - 3)))), rip := u.rip + 7#64}
  have lea : step ⟨.lea .q .rdi (fromReg .rsp), 4⟩ s = u := lea_stack _ _ _ _ live
  have locate : step loadRadix u = v := locate_radix u live
  change observe [⟨.lea .q .rdi (fromReg .rsp), 4⟩, loadRadix, move .rdx .rbx] s = _
  simp only [observe, lea, locate]
  rfl

theorem setup_grants {base : Val} (c : Invocation base) :
    DataGrants c.serialAuthority validSetup (decided c.cpu) := by
  apply grants_of_observes (setup_observes _ (decision_live c))
  intro e member access part
  simp only [setupEvents, validSetup, fromAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h <;> subst e <;> simp at part

theorem edge_grant {base : Val} (c : Invocation base) (valid : c.valid) :
    Crypto.HMACSHA256.X86_64.PermittedAccesses c.serialAuthority (prepared c.cpu) call
      [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨off, inside, rfl⟩
    change off < 5 at inside
    rw [prepared_pc c valid, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code _ (by change 126 + off < 171; omega)
  · intro a present p hit
    have shape := List.mem_singleton.mp present
    subst a
    have loc : (prepared c.cpu).regs.get .rsp - 8#64 = (wideStack c.cpu).base + 40#64 := by
      rw [prepared_stack c, locals, BitVec.sub_sub]
      exact stack_at c.cpu 96 (by decide)
    rw [loc] at hit ⊢
    exact stack_write c 40 8 (by decide) p hit

end Crypto.Kzg.FrFromBytes.X86_64
