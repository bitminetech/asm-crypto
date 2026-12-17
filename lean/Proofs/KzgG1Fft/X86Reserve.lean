import Proofs.KzgBatchInverse.X86Rights
import Proofs.KzgG1Fft.X86Capture

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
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
abbrev Context.Path (c : Context) := Crypto.X86_64.Linked.LinkedReplay (mainFamily c.adx c.base) c.auth

structure Ready (c : Context) (s : Cpu) : Prop where
  layout : Layout c.req c.frame
  code : Crypto.X86_64.FieldReplay.loaded (instructions c.adx) c.base s
  rights : Crypto.Poly1305.X86_64.CodeAuthority (instructions c.adx) c.base c.auth
  read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p
  write : ∀ p, c.req.writable p ∨ c.frame.area.Contains p → canonical p = true ∧ c.auth.writable p

theorem Ready.saveArea {s : Cpu} (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p := h.layout.saved p hp

theorem saved_frame (s : Cpu) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea (byteView s.mem) (byteView (pushedMemory s 6)) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  have eq := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p delta
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]


theorem Ready.outside (h : Ready c c.entry) : Outside c.frame.area (view c.entry) (savedMemory c.entry) :=
  (saved_frame _ h.layout.good).widen h.saveArea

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

theorem pointers_grants (adx : Bool) (s : Cpu) (a : Authority) (live : s.ms = none)
    (count : ReadWord a (s.regs.get .rsi)) :
    DataGrants a (pointers adx) s := by
  refine ⟨⟨[],rfl,by simp⟩,⟨[⟨false,_,8⟩],?_,word_grant a false _ count⟩,⟨[],rfl,by simp⟩,
    ⟨[],rfl,by simp⟩,trivial⟩
  all_goals simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
    [pointers,setupOps,step_mov_reg_reg,step_mov_reg_mem,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem capture_grants (adx : Bool) (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p)
    (count : ReadWord a (s.regs.get .rsi)) : DataGrants a (setup adx) s := by
  rw [capture_bytes,data_grants_append]
  refine ⟨?_,?_⟩
  swap
  · rw [caller_enter_execution _ _ _ live]
    obtain ⟨alive,_,regs,_⟩ := entered_caller_state s 344#64 7
    apply pointers_grants _ _ _ (alive.trans live)
    · rw [regs];exact count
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

  · exact fun j hj => h.read _ (.inl (.inl (.inr
      (caller_region_contains_offset _ h.layout.valid.length j hj))))

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) :
    c.Path c.entry (entryEvents c) (captured c) ∧ Initialized c (captured c) ∧
    Outside c.frame.area (view c.entry) (view (captured c)) := by
  have e := initial_effect c alive
  refine ⟨?_,e,by rw [e.memory];exact h.outside⟩
  have site : c.base = c.base + BitVec.ofNat 64 0 := by simp
  have r := h
  exact (fragment_replay (fragments c.adx).setupOK site r.code r.rights (h.captureRights alive) e.live)

#print axioms Ready.reserve

end Crypto.Kzg.G1Fft.X86_64
