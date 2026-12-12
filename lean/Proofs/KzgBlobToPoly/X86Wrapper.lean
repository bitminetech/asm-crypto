import Proofs.KzgBlobToPoly.X86Arguments
import Proofs.KzgBlobToPoly.X86ParserEntry

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside enteredFrame savedBase)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.Poly1305.X86_64 (execute_append move)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.HMACSHA256.X86_64 (saveSlots)

theorem wrapper_grants_append {auth : Authority} (left right : List Instr) (s : Cpu) :
    WrapperGrants auth (left ++ right) s ↔
      WrapperGrants auth left s ∧ WrapperGrants auth right (execute left s) := by
  induction left generalizing s with
  | nil => simp [WrapperGrants, execute]
  | cons instruction tail ih =>
    simp only [List.cons_append, WrapperGrants, ih, execute, List.foldl_cons, and_assoc]

theorem stack_data {base : Val} (c : Invocation base) (writes : Bool) (off n : Nat) (inside : off + n ≤ 200) :
    DataPermitted c.authority ⟨writes, (stackArea c.cpu).base + BitVec.ofNat 64 off, n⟩ := by
  rintro p ⟨j, hj, rfl⟩
  change j < n at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have held := caller_region_contains_offset _ c.stack_valid (off + j) (by change off + j < 200; omega)
  cases writes
  · exact c.readable _ (.inr (.inl held))
  · exact c.writable _ (.inl held)

private theorem pushes_wrapper {auth : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (pushes : Crypto.Poly1305.X86_64.DataGrants auth (slots.map pushInstruction) s) :
    WrapperGrants auth (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    obtain ⟨r, size⟩ := slot
    obtain ⟨⟨data, effect, allowed⟩, restGrants⟩ := pushes
    exact ⟨⟨data, effect, allowed⟩, ih _ restGrants⟩

theorem count_stable {base : Val} (c : Invocation base) :
    countWord (reservedState c.cpu) = countWord c.cpu := by
  unfold countWord countArea
  rw [reserved_arg c.cpu .rsi (by decide)]
  apply Mem.readN_congr _ _ _ 8
  intro i fit
  let saved := regionSlice (stackArea c.cpu) 152 48
  have slice : 152 + 48 ≤ (stackArea c.cpu).bytes := by change 152 + 48 ≤ 200; decide
  have fixed : countArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have member := caller_region_contains_offset _ (c.fixedValid _ fixed) i fit
  have separate : ¬saved.Contains (c.cpu.regs.get .rsi + BitVec.ofNat 64 i) := by
    intro hit
    exact c.stackFixed _ fixed _ ⟨regionSlice_inside _ _ _ c.stack_valid slice _ hit, member⟩
  have bounds := regionSlice_valid _ _ _ c.stack_valid slice
  have savedBaseEq : saved.base = savedBase c.cpu :=
    congrArg Region.base (stackRegion_slice (c.cpu.regs.get .rsp) 200 152 48 (by decide))
  have outside := caller_outside_delta saved bounds _ separate
  rw [savedBaseEq] at outside
  exact frame_saved_outside .key c.cpu _ outside

private theorem count_grants {base : Val} (c : Invocation base) (u : Cpu)
    (pointer : u.regs.get .rsi = c.cpu.regs.get .rsi) :
    localAccesses u countLoad = some [⟨false, c.cpu.regs.get .rsi, 8⟩] ∧
      ∀ p, DataByte ⟨false, c.cpu.regs.get .rsi, 8⟩ p →
        canonical p = true ∧ c.authority.readable p := by
  refine ⟨?_, ?_⟩
  · simp [countLoad, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, pointer]
  · intro p byte
    obtain ⟨i, hi, rfl⟩ := byte
    have fixed : countArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
    exact c.readable _ (.inl (.inr ⟨_, fixed, caller_region_contains_offset _ (c.fixedValid _ fixed) i hi⟩))
set_option maxHeartbeats 5000000 in
theorem entry_grants {base : Val} (c : Invocation base) : WrapperGrants c.authority enter c.cpu := by
  let saved := (stackArea c.cpu).base + 152#64
  have stack : c.cpu.regs.get .rsp = saved + BitVec.ofNat 64 (8 * saveSlots.length) := by
    change c.cpu.regs.get .rsp = (c.cpu.regs.get .rsp - 200#64) + 152#64 + 48#64
    rw [BitVec.add_assoc]
    exact (BitVec.sub_add_cancel _ _).symm
  have frame := push_grants saveSlots saved c.cpu c.live stack (by
    intro off hit
    change DataPermitted c.authority ⟨true, ((stackArea c.cpu).base + 152#64) + BitVec.ofNat 64 off, 8⟩
    rw [BitVec.add_assoc, show 152#64 = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add]
    exact stack_data c true (152 + off) 8 (by change off + 8 ≤ 48 at hit; omega))
  change WrapperGrants c.authority (saveSlots.map pushInstruction ++
    [reserveInstruction, move .rbx .rdx, move .rbp .rdi, countLoad, indexZero]) c.cpu
  rw [wrapper_grants_append]
  let t := execute (saveSlots.map pushInstruction) c.cpu
  have frameEq : execute [reserveInstruction] t = reservedState c.cpu := by
    have pushed := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots c.cpu c.live
    change t = _ at pushed
    rw [pushed]
    change step reserveInstruction _ = _
    rw [reserveInstruction, step_sub_reg_imm _ _ _ (by exact c.live), Value.writeView_q, Value.trunc_q]
    simp [Cpu.getReg, Flags.subResult, reservedState, Value.trunc_q]
  have first := move_effect (reservedState c.cpu) .rbx .rdx c.live
  have second := move_effect (step (move .rbx .rdx) (reservedState c.cpu)) .rbp .rdi
    (by rw [first]; exact c.live)
  refine ⟨pushes_wrapper _ _ frame, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ?_, ⟨[], rfl, by simp⟩, trivial⟩
  have pointer : (step (move .rbp .rdi) (step (move .rbx .rdx) (step reserveInstruction t))).regs.get .rsi =
      c.cpu.regs.get .rsi := by
    change (step (move .rbp .rdi) (step (move .rbx .rdx) (execute [reserveInstruction] t))).regs.get .rsi = _
    rw [frameEq, second, first]
    change (((reservedState c.cpu).regs.set .rbx _).set .rbp _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
    exact reserved_arg c.cpu .rsi (by decide)
  obtain ⟨observed, rights⟩ := count_grants c _ pointer
  refine ⟨[⟨false, c.cpu.regs.get .rsi, 8⟩], observed, ?_⟩
  intro a member p byte
  obtain rfl := List.mem_singleton.mp member
  exact rights _ byte

theorem entry_path {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu (wrapperEvents enter c.cpu) (entered c.cpu) := by
  have precise := enter_effect c.cpu c.live
  have lastLive := (enter_fields c.cpu c.live).live.trans c.live
  have native := wrapper_fragment (ops := enter) (off := 0) (by decide +kernel)
    (c.image .wrapper) (c.code .wrapper) (by simpa only [BitVec.add_zero] using c.pc)
    (precise.symm ▸ lastLive) (entry_grants c)
  exact precise ▸ native

def continueAt (base : Val) := base + 50#64

def enteredChild (base : Val) (s : Cpu) : Cpu := {s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (continueAt base)
  rip := parserBase base }

theorem call_effect {base : Val} {s : Cpu} (site : s.rip = base + 45#64)
    (live : s.ms = none) (target : canonical (parserBase base) = true) :
    step call s = enteredChild base s := by
  have goes : s.rip + 5#64 + BitVec.ofInt 64 (x86ParserDelta - (x86ParserCall + 5)) = parserBase base := by
    rw [site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [call, step_call_rel _ live (goes.symm ▸ target), goes, enteredChild, continueAt]
  have next : s.rip + 5#64 = base + 50#64 := by rw [site, BitVec.add_assoc]; rfl
  rw [next]
  rfl

theorem call_path {base : Val} (c : Invocation base) {s : Cpu}
    (site : s.rip = base + 45#64) (live : s.ms = none)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64)
    (image : loaded x86Instructions base s) :
    LinkedReplay (family base) c.authority s
      [(s.rip, call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (enteredChild base s) := by
  have target : canonical (parserBase base) = true := by
    simpa using canonical_site c (.child .wrapper) 0 (by decide +kernel)
  have effect := call_effect site live target
  have observed : Image.observes .wrapper s call = some [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    have distinct : call ≠ scaleIndex := by decide +kernel
    rw [Image.observes, if_neg distinct]
    rfl
  have stackByte : s.regs.get .rsp - 8#64 = (stackArea c.cpu).base + BitVec.ofNat 64 136 := by
    rw [sp, BitVec.sub_sub]
    change c.cpu.regs.get .rsp - 64#64 = c.cpu.regs.get .rsp - 200#64 + 136#64
    have size : (200#64 : Val) = 64#64 + 136#64 := rfl
    rw [size, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have data : DataPermitted c.authority ⟨true, s.regs.get .rsp - 8#64, 8⟩ := by
    rw [stackByte]
    exact stack_data c true 136 8 (by decide)
  rw [← effect]
  exact wrapper_step image (c.code .wrapper) site live (by decide +kernel) (by decide +kernel)
    (.directCall _) observed (fun access hit => (List.mem_singleton.mp hit).symm ▸ data)

end Crypto.Kzg.BlobToPoly.X86_64
