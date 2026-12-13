import Proofs.BlsPsi.X86ADXRealCopy
import Proofs.BlsPsi.X86ADXLocal

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord Copied)

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    DataGrants a copyWord s := by
  simp only [copyWord, DataGrants]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within


structure CopyRights (a : Authority) (s : Cpu) : Prop where
  target : (copiedRegion (dst s) 6).Valid
  source : (copiedRegion (src s) 6).Valid
  distinct : (copiedRegion (dst s) 6).Disjoint (copiedRegion (src s) 6)
  read : ∀ j < 48, canonical (src s+BitVec.ofNat 64 j) = true ∧ a.readable (src s+BitVec.ofNat 64 j)
  write : ∀ j < 48, canonical (dst s+BitVec.ofNat 64 j) = true ∧ a.writable (dst s+BitVec.ofNat 64 j)

set_option maxRecDepth 15000 in
theorem copying_grants {a : Authority} {s : Cpu} (live : s.ms = none) (rights : CopyRights a s)
    (n : Nat) (fits : n ≤ 6) :
    DataGrants a (List.replicate n copyWord).flatten s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have effect := Crypto.BlsFp2Mul.X86_64.copy_six s live rights.target rights.source (.inr rights.distinct) n (by omega)
    simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,data_grants_append]
    refine ⟨ih (by omega),word_grants _ a effect.live ?_ ?_⟩
    · intro i within
      rw [effect.source,BitVec.add_assoc,← BitVec.ofNat_add]
      exact rights.read _ (by omega)
    · intro i within
      rw [effect.target,BitVec.add_assoc,← BitVec.ofNat_add]
      exact rights.write _ (by omega)

theorem real_copy_linked {base : Val} {a : Authority} {s : Cpu} {y : Bool}
    (pc : s.rip = base+BitVec.ofNat 64 (realSite y)) (live : s.ms = none)
    (mapped : loaded x86ADXInstructions base s) (code : CodeAuthority x86ADXInstructions base a)
    (rights : CopyRights a (execute (realSetup y) s)) :
    LinkedReplay (wrapper base) a s (localTrace (realCode y) s) (execute (realCode y) s) := by
  have args := real_arguments y s live
  have legal : DataGrants a (realCode y) s := by
    rw [realCode,data_grants_append]
    refine ⟨?_,copying_grants args.live rights 6 (by decide)⟩
    cases y <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have out := real_copied y s live (args.target ▸ rights.target) (args.source ▸ rights.source)
    (args.target ▸ args.source ▸ rights.distinct)
  exact walk_local (real_checked y) (by cases y <;> decide +kernel) pc mapped code legal out.live

end Crypto.BlsPsi.X86_64.ADX
