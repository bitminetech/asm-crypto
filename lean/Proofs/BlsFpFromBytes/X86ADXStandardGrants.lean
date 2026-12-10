import Proofs.BlsFpFromBytes.X86ADXStandardTraceCompare
import Proofs.BlsFpFromBytes.X86ADXStandardReturn
import Proofs.BlsFpCanonical.X86Grants

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move)
open Crypto.HMACSHA256.X86_64 (move_reg lea_stack)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromDigest.X86_64 (observe grants_of_observes fromAddresses slot decodeWord)

open Crypto.BlsFpCanonical.X86_64 (wideStack stack locals nestedEntry suffixEvents stackRelease pop_offset)
open Crypto.Kzg.FrCanonical.X86_64 (observations)
open Crypto.HMACSHA256.X86_64 (returnSlots)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses)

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
  change (wideStack c.cpu).base.toNat + 168 ≤ 2 ^ 64
  change (wideStack c.cpu).base.toNat + 176 ≤ 2 ^ 64 at full
  omega

theorem stack_read {base : Val} (c : Invocation base) (off width : Nat) (within : off + width ≤ 176) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨false, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window (write := false) c.stackValid c.readStack off width within

theorem stack_write {base : Val} (c : Invocation base) (off width : Nat) (within : off + width ≤ 168) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  window (write := true) (write_valid c) c.writeStack off width within

private theorem stack_at (s : Cpu) (off : Nat) (fits : off ≤ 168) :
    stack s - BitVec.ofNat 64 off = (wideStack s).base + BitVec.ofNat 64 (168 - off) := by
  change stack s - BitVec.ofNat 64 off = (stack s - 168#64) + BitVec.ofNat 64 (168 - off)
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 168 off (by omega) fits]
  bv_omega


theorem Invocation.wrapperCode {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.authority :=
  ⟨fun j inside => c.codeRights _ (caller_region_contains_offset _ c.codeValid _ inside), c.codeReadOnly⟩

theorem Invocation.calleeCode {base : Val} (c : Invocation base) :
    CodeAuthority Crypto.BlsFpMul.Standard.x86ADXInstructions (multiplyBase base) c.authority :=
  ⟨fun j inside => c.calleeRights _ (caller_region_contains_offset _ c.calleeValid _ inside), c.codeReadOnly⟩

private theorem input_read {base : Val} (c : Invocation base) (off : Nat) (within : off + 8 ≤ 48) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority
      ⟨false, c.cpu.regs.get .rdi + BitVec.ofNat 64 off, 8⟩ :=
  window (write := false) c.inputValid c.readInput off 8 within

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem Invocation.entry_grants {base : Val} (c : Invocation base) :
    DataGrants c.authority (beforeTest ++ [test]) c.cpu := by
  apply grants_of_observes (observe_decision c)
  intro e member access part ptr hit
  have localWrite (off : Nat) (fits : off + 8 ≤ 48) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, stack c.cpu - 104#64 + BitVec.ofNat 64 off, 8⟩ := by
    rw [show stack c.cpu - 104#64 = (wideStack c.cpu).base + 64#64 from stack_at _ 104 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_write c (64 + off) 8 (by omega)
  have save (off : Nat) (fits : 8 ≤ off) (inside : off ≤ 168) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, stack c.cpu - BitVec.ofNat 64 off, 8⟩ := by
    rw [stack_at c.cpu off inside]
    exact stack_write c (168 - off) 8 (by omega)
  have localRead (off : Nat) (fits : off + 8 ≤ 48) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨false, stack c.cpu - 104#64 + BitVec.ofNat 64 off, 8⟩ := by
    rw [show stack c.cpu - 104#64 = (wideStack c.cpu).base + 64#64 from stack_at _ 104 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_read c (64 + off) 8 (by omega)
  have constantRead (off : Nat) (fits : off + 8 ≤ 48) :
      Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨false, modulusAddress base + BitVec.ofNat 64 off, 8⟩ := by
    rw [← constants_address]
    exact window (write := false) c.parserValid c.readParser off 8 fits
  simp only [decisionEvents, inputEvents, operandEvents, literalOperations, Crypto.HMACSHA256.X86_64.saveEvents, Crypto.HMACSHA256.X86_64.saveSlots,
    compareEvents, compareLimbs, compareWord, decodeWord, fromAddresses, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst e
  all_goals simp only [slot, List.mem_singleton, List.not_mem_nil] at part
  all_goals subst access
  all_goals try simp only [BitVec.sub_sub, BitVec.add_zero] at hit
  · exact save 8 (by decide) (by decide) ptr hit
  · exact save 16 (by decide) (by decide) ptr hit
  · exact save 24 (by decide) (by decide) ptr hit
  · exact save 32 (by decide) (by decide) ptr hit
  · exact save 40 (by decide) (by decide) ptr hit
  · exact save 48 (by decide) (by decide) ptr hit
  · exact input_read c 40 (by decide) ptr hit
  · exact localWrite 0 (by decide) ptr (by simpa using hit)
  · exact input_read c 32 (by decide) ptr hit
  · exact localWrite 8 (by decide) ptr hit
  · exact input_read c 24 (by decide) ptr hit
  · exact localWrite 16 (by decide) ptr hit
  · exact input_read c 16 (by decide) ptr hit
  · exact localWrite 24 (by decide) ptr hit
  · exact input_read c 8 (by decide) ptr hit
  · exact localWrite 32 (by decide) ptr hit
  · exact input_read c 0 (by decide) ptr (by simpa using hit)
  · exact localWrite 40 (by decide) ptr hit
  · exact localRead 0 (by decide) ptr (by simpa using hit)
  · exact constantRead 0 (by decide) ptr (by simpa using hit)
  · exact localRead 8 (by decide) ptr hit
  · exact constantRead 8 (by decide) ptr hit
  · exact localRead 16 (by decide) ptr hit
  · exact constantRead 16 (by decide) ptr hit
  · exact localRead 24 (by decide) ptr hit
  · exact constantRead 24 (by decide) ptr hit

  · exact localRead 32 (by decide) ptr hit
  · exact constantRead 32 (by decide) ptr hit
  · exact localRead 40 (by decide) ptr hit
  · exact constantRead 40 (by decide) ptr hit

private theorem supported_code {offset : Nat} {ops : List Instr} (checked : checkFragment offset ops = true) :
    ∀ i ∈ ops, ∀ s, (localAccesses s i).isSome = true := by
  induction ops generalizing offset with
  | nil => simp
  | cons head tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at checked
    intro i there s
    rcases List.mem_cons.mp there with rfl | later
    · have shape := wrapper_form checked.1.1.2
      cases shape with
      | scalar supported =>
        obtain ⟨form, same⟩ := supported
        rcases i with ⟨op, width⟩
        change op = form.op at same
        subst op
        cases form
        case count => rename_i increment width operand; cases increment <;> rfl
        all_goals rfl
      | negate same => subst i; rfl
    · exact ih checked.2 i later s

theorem grants_from_observations (ops : List Instr) (authority : Authority) (s : Cpu)
    (accesses : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
      (if a.write then authority.writable p else authority.readable p))
    (supported : ∀ i ∈ ops, ∀ state, (localAccesses state i).isSome = true) :
    DataGrants authority ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨as, observed⟩ := Option.isSome_iff_exists.mp (supported i List.mem_cons_self s)
    refine ⟨⟨as, observed, ?_⟩, ih _ ?_ ?_⟩
    · intro a seen p hit
      exact accesses _ List.mem_cons_self a (by simpa only [observed, Option.getD_some] using seen) p hit
    · intro e hit
      exact accesses e (List.mem_cons_of_mem _ hit)
    · exact fun op hit => supported op (List.mem_cons_of_mem _ hit)

theorem return_grants {base : Val} (c : Invocation base) (s : Cpu) (code : Val) (live : s.ms = none)
    (fit : Value.trunc .d code = code) (sp : s.regs.get .rsp = locals c.cpu)
    (checked : ∃ off, checkFragment off (tail code) = true) :
    DataGrants c.authority (tail code) s := by
  obtain ⟨off, tested⟩ := checked
  apply grants_from_observations _ _ _ ?_ (supported_code tested)
  intro e seen a member p byte
  rw [tail_observations s code fit live, parserTailEvents, suffixEvents] at seen
  rcases List.mem_cons.mp seen with rfl | rest
  · cases member
  rcases List.mem_cons.mp rest with rfl | returns
  · cases member
  obtain ⟨i, hits, location⟩ := pop_offset returnSlots _ _ returns member
  change i ≤ 6 at hits
  rw [location, sp, show locals c.cpu = (wideStack c.cpu).base + 64#64 from stack_at c.cpu 104 (by decide),
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at byte ⊢
  exact stack_read c _ 8 (by omega) p byte

theorem Invocation.mul_grants {base : Val} (c : Invocation base) (ready : CallReady c) :
    Crypto.BlsFpMul.X86_64.ADX.CallGrants c.authority (multiplyBase base) (called c.cpu) := by
  constructor
  · intro off width fits
    have pos : locals c.cpu = (wideStack c.cpu).base + 64#64 := stack_at c.cpu 104 (by decide)
    rw [ready.left, pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_read c (64 + off) width (by omega)
  · intro off width fits
    rw [ready.right]
    exact window (write := false) c.radixValid c.readRadix off width fits
  · intro off width fits
    rw [ready.destination]
    exact window (write := true) c.outputValid c.writeOutput off width fits
  · intro off fits
    rw [ready.saved_base]
    exact stack_read c off 8 (by omega)
  · intro off fits
    rw [ready.saved_base]
    exact stack_write c off 8 (by omega)
  · rw [ready.stack, show nestedEntry c.cpu = (wideStack c.cpu).base + 56#64 from stack_at c.cpu 112 (by decide)]
    exact stack_read c 56 8 (by decide)
  · intro off width atLeast fits
    have room : off - Crypto.BlsFpMul.Standard.x86ADXModulusOffset + width ≤ 56 := by omega
    have grant := window (write := false) c.constantsValid c.readConstants _ _ room
    simpa only [constantsRegion, Crypto.BlsFpMul.X86_64.ADX.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le atLeast] using grant


def setupEvents (pc : Val) : List Event := fromAddresses validSetup pc [[], [], []]

theorem setup_observes (s : Cpu) (live : s.ms = none) : observe validSetup s = some (setupEvents s.rip) := by
  let u : Cpu := {s with regs := s.regs.set .rdi (s.regs.get .rsp + 0#64), rip := s.rip + 4#64}
  let radix : Instr := ⟨.lea .q .rsi {ripRel := true, disp := BitVec.ofNat 64 (x86PoolDelta + 104 - (x86CallOffset - 3))}, 7⟩
  have lea : step ⟨.lea .q .rdi (fromReg .rsp), 4⟩ s = u := lea_stack _ _ _ _ live
  change observe [⟨.lea .q .rdi (fromReg .rsp), 4⟩, radix, move .rdx .rbx] s = _
  simp only [observe, lea]
  simp (config := {decide := true}) [setupEvents, validSetup, fromAddresses, u, radix, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, live, Cpu.setReg,
    Cpu.setRip, Ea.addr, Ea.offset, Value.writeView, BitVec.add_assoc, move, fromReg]

theorem setup_grants {base : Val} (c : Invocation base) :
    DataGrants c.authority validSetup (decided c.cpu) := by
  apply grants_of_observes (setup_observes _ (decision_live c))
  intro e member access part
  simp only [setupEvents, validSetup, fromAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h <;> subst e <;> simp at part

theorem edge_grant {base : Val} (c : Invocation base) (valid : c.valid) :
    Crypto.HMACSHA256.X86_64.PermittedAccesses c.authority (prepared c.cpu) call
      [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩] := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨off, inside, rfl⟩
    change off < 5 at inside
    rw [prepared_pc c valid, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code _ (by change 174 + off < 219; omega)
  · intro a present p hit
    have shape := List.mem_singleton.mp present
    subst a
    have loc : (prepared c.cpu).regs.get .rsp - 8#64 = (wideStack c.cpu).base + 56#64 := by
      rw [prepared_stack c, locals, BitVec.sub_sub]
      exact stack_at c.cpu 112 (by decide)
    rw [loc] at hit ⊢
    exact stack_write c 56 8 (by decide) p hit

end Crypto.BlsFpFromBytes.StandardADXX86_64
