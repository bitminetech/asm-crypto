import Proofs.BlsFpFromBytes64.X86Body
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView byteView_read64 savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction pop_step restoreSlot releaseFrame release_step
  restoredState return_run restored_stack_and_link restored_register restored_live savedOffset frame_saved_word savedBase)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrFromDigest.X86_64 (DataGrants observe)
open Crypto.ChaCha20.X86_64 (execute)

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1),
      canonical (s.regs.get .rsp + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨i, hi, rfl⟩ := hit
    exact fits i hi
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simpa using hi))⟩, True.intro⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

theorem link_word {base : Val} (c : Invocation profile base) {s : Cpu} {events : List Event}
    (run : LinkedReplay (family profile base) c.authority c.cpu events s) :
    s.mem.readSize .q (link c.cpu).base = c.cpu.mem.readSize .q (link c.cpu).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := (link c.cpu).base + BitVec.ofNat 64 j.val
  have found : (link c.cpu).Contains p := caller_region_contains_offset _ c.linkValid _ j.isLt
  have outside : ¬c.authority.writable p := by
    intro bad
    rcases c.permissions.write p bad with dest | stack
    · exact c.outputLink p ⟨dest, found⟩
    · exact c.stackLink p ⟨stack, found⟩
  have same := run.keeps_unwritable p outside
  change some (none, s.mem.read p) = some (none, c.cpu.mem.read p)
  rw [same]

theorem tail_grants {base : Val} (c : Invocation profile base) {s : Cpu} (body : BodyResult c s) :
    DataGrants c.authority (returnCode 152 7) s := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ body.live]
  have live : (releaseFrame s 152#64 7).ms = none := body.live
  apply pop_grants _ (releaseFrame s 152#64 7) returnSlots live (by decide +kernel)
  intro i hit
  have fits : i < 56 := hit
  have addr : (releaseFrame s 152#64 7).regs.get .rsp + BitVec.ofNat 64 i =
      (stack c.cpu).base + BitVec.ofNat 64 (216 + i) := by
    rw [releaseFrame, Regs.get_set_same, body.stack]
    change c.cpu.regs.get .rsp - 200#64 + 152#64 + BitVec.ofNat 64 i =
      c.cpu.regs.get .rsp - 264#64 + BitVec.ofNat 64 (216 + i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  rw [addr]
  by_cases saved : i < 48
  · exact c.readStack _ (caller_region_contains_offset _ c.stackValid _ (by change 216 + i < 264; omega))
  · have returnAddr : (stack c.cpu).base + BitVec.ofNat 64 (216 + i) =
        (link c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      change c.cpu.regs.get .rsp - 264#64 + BitVec.ofNat 64 (216 + i) =
        c.cpu.regs.get .rsp + BitVec.ofNat 64 (i - 48)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [returnAddr]
    exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i - 48 < 8; omega))

def returned (profile : Profile) (s : Cpu) : Cpu := restoredState (afterSum profile s) 152#64 7

structure ReturnResult {base : Val} (c : Invocation profile base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0
  live : out.ms = none
  pc : out.rip = c.cpu.mem.readSize .q (link c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  memory : out.mem = (afterSum profile c.cpu).mem

open Crypto.HMACSHA256.X86_64 (readyReturn restoreSlot)

private theorem restored_status (s : Cpu) : (restoredState s 152#64 7).regs.get .rax = s.regs.get .rax := by
  have sp : GPR.rsp ≠ .rax := by decide
  have keep (ops : List (GPR × Nat)) (t : Cpu)
      (otherwise : ∀ item ∈ ops, item.1 ≠ .rax) : (ops.foldl restoreSlot t).regs.get .rax = t.regs.get .rax := by
    induction ops generalizing t with
    | nil => rfl
    | cons item todo ih =>
      rw [List.foldl_cons, ih _ (fun item h => otherwise item (List.mem_cons_of_mem _ h))]
      exact (Regs.get_set_ne _ _ _ _ (otherwise item (List.mem_cons_self ..))).trans
        (Regs.get_set_ne _ _ _ _ sp)
  have chosen : ∀ item ∈ returnSlots, item.1 ≠ .rax := by
    intro item h
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [restoredState, Regs.get_set_ne _ _ _ _ sp, readyReturn, keep _ _ chosen]
  exact Regs.get_set_ne _ _ _ _ sp

attribute [local irreducible] afterSum execute restoredState

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem tail_path {base : Val} (c : Invocation profile base) {events : List Event}
    (run : LinkedReplay (family profile base) c.authority c.cpu events (afterSum profile c.cpu))
    (body : BodyResult c (afterSum profile c.cpu)) :
    ∃ tail, LinkedReplay (family profile base) c.authority (afterSum profile c.cpu) tail (returned profile c.cpu) ∧
      ReturnResult c (returned profile c.cpu) ∧ observe (returnCode 152 7) (afterSum profile c.cpu) = some tail := by
  let s := afterSum profile c.cpu
  have retAddr (off : Val) : s.regs.get .rsp + 152#64 + off = c.cpu.regs.get .rsp - 48#64 + off := by
    rw [body.stack]
    congr 1
    bv_omega
  have linkAddr : s.regs.get .rsp + 152#64 + 48#64 = (link c.cpu).base := by
    rw [retAddr, BitVec.sub_add_cancel]
    rfl
  have canReturn : canonical (s.mem.readSize .q (s.regs.get .rsp + 152#64 + 48#64)) = true := by
    rw [linkAddr, link_word c run]
    exact c.returnCanonical
  have evaluates : execute (returnCode 152 7) s = returned profile c.cpu := by
    unfold execute
    change X86.run (returnCode 152#64 7) s = restoredState s 152#64 7
    exact return_run s 152#64 7 body.live canReturn
  have live : (execute (returnCode 152 7) s).ms = none := by
    rw [evaluates]
    exact (restored_live s 152#64 7).trans body.live
  have fetched := c.codeAuthority .wrapper
  have entry : Crypto.X86_64.Linked.CodeAuthority x86Instructions base c.authority := ⟨fetched.code, fetched.separate⟩
  obtain ⟨tail, suffix⟩ := wrapper_replay return_checked body.pc (run.keeps_code entry (c.loaded .wrapper))
    fetched (tail_grants c body) live
  rw [evaluates] at suffix
  obtain ⟨stack, pc, mem⟩ := restored_stack_and_link s 152#64 7
  have stackAt : (returned profile c.cpu).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
    change (restoredState s 152#64 7).regs.get .rsp = _
    rw [stack, retAddr]
    bv_omega
  have restored (i : Fin 6) : (returned profile c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
    change (restoredState s 152#64 7).regs.get (savedReg i) = _
    have off : savedOffset i = 8 * (5 - i.val) := rfl
    rw [restored_register s 152#64 7 i, retAddr, ← off]
    have same : c.cpu.regs.get .rsp - 48#64 = (saved c.cpu).base := (saved_address c.cpu).symm
    rw [same, byteView_read64, ← frame_saved_word .entry c.cpu i, ← saved_address, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply body.frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (regionSlice_valid _ 216 48 c.stackValid (by change _ ≤ 264; decide)) _
      (by change savedOffset i + j.val < 48; rw [off]; have := i.isLt; have := j.isLt; omega)
  have returnedPC : (returned profile c.cpu).rip = c.cpu.mem.readSize .q (link c.cpu).base := by
    change (restoredState s 152#64 7).rip = _
    rw [pc, linkAddr, link_word c run]
  have status : (returned profile c.cpu).regs.get .rax = 0 := (restored_status s).trans body.status
  exact ⟨tail, wrapper_family (p := profile) suffix, ⟨status, (restored_live s 152#64 7).trans body.live, returnedPC, stackAt, restored, mem⟩, replay_observes suffix⟩

end Crypto.BlsFpFromBytes64.X86_64
