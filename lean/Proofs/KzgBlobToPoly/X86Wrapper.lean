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
    [reserveInstruction, move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, indexZero]) c.cpu
  rw [wrapper_grants_append]
  exact ⟨pushes_wrapper _ _ frame, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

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
