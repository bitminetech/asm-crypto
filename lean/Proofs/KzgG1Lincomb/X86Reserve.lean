import Proofs.KzgBatchInverse.X86Rights
import Proofs.KzgG1Lincomb.X86Initial

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
variable {c : Context}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (data_grants_append execute_append callerEnter caller_enter_execution
  entered_caller_state loadWord move move_effect localAccesses)
open Crypto.HMACSHA256.X86_64 (saveRegister savedBase)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved)

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : X86.step inst s = saveRegister s slot := by
      change X86.step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next


open Crypto.Kzg.BatchInverse.X86_64 (ReadWord word_grant)

open Crypto.ChaCha20.X86_64 (fromReg)
theorem pointers_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (count : ReadWord a (s.regs.get .rdx)) (work : ReadWord a (s.regs.get .rcx)) :
    DataGrants a pointers s := by
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,_,8⟩],?_,word_grant a false _ count⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,_,8⟩],?_,word_grant a false _ work⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
    [pointers,setupOps,step_mov_reg_reg,step_mov_reg_mem,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,step_lea,step_shift_reg_nonzero,step_add_operand]

theorem capture_grants (adx : Bool) (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p)
    (count : ReadWord a (s.regs.get .rdx)) (work : ReadWord a (s.regs.get .rcx)) : DataGrants a (setup adx) s := by
  rw [capture_bytes,data_grants_append]
  refine ⟨?_,?_⟩
  swap
  · rw [caller_enter_execution _ _ _ live]
    obtain ⟨alive,_,regs,_⟩ := entered_caller_state s 40#64 4
    apply pointers_grants _ _ (alive.trans live)
    · rw [regs];exact count
    · rw [regs];exact work
  rw [callerEnter,data_grants_append]
  refine ⟨push_grants _ _ _ live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩
  intro i fits j byte aligned
  change i < 48 at fits
  have tight : i ≤ 40 := by omega
  have address : s.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j =
      (entrySaved s).base+BitVec.ofNat 64 (40 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [entrySaved,savedBase,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
    omega
  rw [address]
  apply write
  exact caller_region_contains_offset _ valid _ (by change 40 - i + j < 48; omega)

theorem Ready.captureRights (h : Ready c c.entry) (live : c.entry.ms = none) :
    DataGrants c.auth (setup c.adx) c.entry := by
  have eq : entrySaved c.entry = c.frame.savedArea := by rw [h.layout.good.saved_eq];rfl
  apply capture_grants _ _ _ live
  · rw [eq];exact save_valid h.layout.good
  · rw [eq];exact fun p hp => h.write p (.inr (h.saveArea p hp))

  · exact fun j hj => h.read _ (.inl (.inl (.inr (.inr
      (caller_region_contains_offset _ h.layout.valid.length j hj)))))
  · exact fun j hj => h.read _ (.inl (.inr (.inl
      (caller_region_contains_offset _ h.layout.valid.scratch j (lt_of_lt_of_le hj h.layout.valid.header)))))

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) (input : c.req.Inputs (view c.entry)) :
    c.Path c.entry (entryEvents c) (captured c) ∧ Initialized c (captured c) ∧
    Outside c.frame.area (view c.entry) (view (captured c)) := by
  have e := initial_effect h alive input
  refine ⟨?_,e,by rw [e.memory];exact h.outside⟩
  have site : c.base = c.base + BitVec.ofNat 64 0 := by simp
  have r := h
  exact (fragment_replay (fragments c.adx).setupOK site r.code r.rights (h.captureRights alive) e.live)

variable {s t : Cpu}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
theorem Ready.next {es : Events} (h : Ready c s) (path : c.Path s es t) : Ready c t := by
  exact ⟨h.layout,path.keeps_code ⟨h.rights.code,h.rights.separate⟩ h.code,h.rights,h.read,h.write⟩

#print axioms Ready.reserve

end Crypto.Kzg.G1Lincomb.X86_64
