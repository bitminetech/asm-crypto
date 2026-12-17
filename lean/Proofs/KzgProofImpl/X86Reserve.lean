import Proofs.KzgProofImpl.X86Front
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Kzg.BatchInverse (load_same)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.Poly1305.X86_64 (data_grants_append execute_append callerEnter caller_enter_execution
  entered_caller_state loadWord move move_effect localAccesses)
open Crypto.HMACSHA256.X86_64 (saveRegister savedBase)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved)
private theorem capture_ok (adx : Bool) : checkFragment adx 0 capture = true := by cases adx <;> decide +kernel

theorem Ready.saveArea {s : Cpu} (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p := h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes];decide) p hp

theorem saved_frame (s : Cpu) (space : FrameFit (layoutAt s)) :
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


open Crypto.Kzg.BatchInverse (load_same)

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

theorem capture_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p)
    : DataGrants a capture s := by
  rw [capture_bytes,data_grants_append]
  refine ⟨?_,⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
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
    DataGrants c.auth capture c.entry := by
  have eq : entrySaved c.entry = c.frame.savedArea := by rw [h.layout.good.saved_eq];rfl
  apply capture_grants _ _ live
  · rw [eq];exact save_valid h.layout.good
  · rw [eq];exact fun p hp => h.write p (.inl (h.saveArea p hp))

def captured (s : Cpu) := execute capture s
def entryEvents (s : Cpu) := parentTrace capture s
def Live (s : Cpu) := s.ms = none

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) :
    c.Path c.entry (entryEvents c.entry) (captured c.entry) ∧
    Initialized c.entry (captured c.entry) ∧ Active c (captured c.entry) ∧
    Outside c.frame.area (view c.entry) (view (captured c.entry)) := by
  have e := initial_effect c.entry alive
  have p : c.Path c.entry (entryEvents c.entry) (captured c.entry) :=
    Walk.main (fragment_replay (capture_ok c.adx) (by simp [Context.base]) h.code
      h.rights (h.captureRights alive) e.live)
  have away : Outside c.frame.area (view c.entry) (view (captured c.entry)) := by
    change Outside c.frame.area (view c.entry) (byteView (execute capture c.entry).mem)
    rw [e.memory]
    exact h.outside
  refine ⟨p,e,⟨h.next p (fun q hq _ => away q hq),?_⟩,away⟩
  intro q _
  unfold captured
  rw [e.memory]
  rfl

end Crypto.Kzg.ProofImpl.X86_64
