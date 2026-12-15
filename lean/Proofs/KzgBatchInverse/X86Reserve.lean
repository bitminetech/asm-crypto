import Proofs.KzgBatchInverse.X86Unit

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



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

variable {c : Context} {s t : Cpu}

def capture := initial
def reserved (s : Cpu) := execute capture s

theorem capture_ok (adx : Bool) : checkFragment adx 0 capture = true := by
  cases adx <;> decide +kernel

theorem Ready.saveArea (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p :=
  h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes]; decide) p hp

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
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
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

theorem pointers_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : ReadWord a (s.regs.get .rsi)) :
    DataGrants a [move .rbx .rdx,move .rbp .rdi,loadWord .r12 .rsi 0 3] s := by
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,_,8⟩],?_,word_grant a false _ read⟩,trivial⟩
  rw [Crypto.Poly1305.X86_64.move_effect _ _ _ live,Crypto.Poly1305.X86_64.move_effect _ _ _ (by exact live)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Regs.get_set_ne]

theorem capture_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p)
    (read : ReadWord a (s.regs.get .rsi)) : DataGrants a capture s := by
  rw [capture,initial,data_grants_append,caller_enter_execution _ _ _ live]
  obtain ⟨alive,atMoves,registers,memory⟩ := entered_caller_state s 72#64 4
  refine ⟨?_,pointers_grants a _ (alive.trans live) ?_⟩
  case refine_2 => simp (config := {decide := true}) only [registers,Regs.get_set_ne];exact read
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
  · intro j hj
    exact h.read _ (.inl (.inr (caller_region_contains_offset _ h.layout.valid.length j hj)))

end Crypto.Kzg.BatchInverse.X86_64
