import Proofs.BlsG1Mul.X86OneCopy

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsG1Add.Standard.X86_64 (loadLimb storeLimb load_limb copyAddress ReadWord WriteWord)
open Crypto.BlsG1Double (pointRegion)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem word_grant (a : Authority) (write : Bool) (p : Val)
    (rights : ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (p+BitVec.ofNat 64 j) else a.readable (p+BitVec.ofNat 64 j))) :
    ∀ x ∈ ([⟨write,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact rights _ width

theorem one_limb_grants (s : Cpu) (a : Authority) (i : Nat) (live : s.ms = none)
    (read : ReadWord a (copyAddress s i)) (write : WriteWord a (s.regs.get .rdx+BitVec.ofNat 64 (8 * i))) :
    DataGrants a (copyOneLimb i) s := by
  let t := step (loadLimb i) s
  refine ⟨⟨[⟨false,copyAddress s i,8⟩],?_,word_grant _ false _ read⟩,
    ⟨[⟨true,t.regs.get .rdx+BitVec.ofNat 64 (8 * i),8⟩],?_,word_grant _ true _ ?_⟩,trivial⟩
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,loadLimb,copyAddress,Crypto.ChaCha20.X86_64.fromReg,
      Ea.addr,Ea.offset,Size.bytes,t]
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,storeLimb,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes,t]
  · change WriteWord a ((step (loadLimb i) s).regs.get .rdx+BitVec.ofNat 64 (8 * i))
    rw [load_limb _ _ live]
    simpa [Regs.get_set_ne] using write

theorem copy_one_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (poolValid : (⟨s.regs.get .rcx,48⟩ : Region).Valid)
    (dstValid : (pointRegion (s.regs.get .rdx)).Valid)
    (apart : (pointRegion (s.regs.get .rdx)).Disjoint ⟨s.regs.get .rcx,48⟩)
    (read : ∀ i : Fin 6, ReadWord a (s.regs.get .rcx+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord a (s.regs.get .rdx+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (n : Nat) (bound : n ≤ 6) : DataGrants a (copyOne n) s := by
  induction n with
  | zero => trivial
  | succ k ih =>
    let t := execute (copyOne k) s
    have old := copy_one s live poolValid dstValid apart k (by omega)
    have small : k < 6 := by omega
    rw [copyOne,data_grants_append]
    refine ⟨ih (by omega),one_limb_grants t a k old.live ?_ ?_⟩
    · rw [copyAddress,old.stable .rcx (by decide)]
      exact read ⟨k,small⟩
    · rw [old.stable .rdx (by decide)]
      exact write ⟨k,small⟩

#print axioms one_limb_grants
#print axioms copy_one_grants
end Crypto.BlsG1Mul.Standard.X86_64
