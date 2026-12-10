import Proofs.BlsG1Mul.X86OneCopyGrants

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsG1Add.Standard.X86_64 (storeLimb fillZ zeroLimb fill_z zero_limb_effect WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem zero_word_grant (a : Authority) (p : Val) (write : WriteWord a p) :
    ∀ x ∈ ([⟨true,p,8⟩] : List DataAccess), ∀ y, DataByte x y → canonical y = true ∧
      (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact write _ width

theorem zero_limb_grants (s : Cpu) (a : Authority) (write : WriteWord a (s.regs.get .rcx)) :
    DataGrants a zeroLimb s := by
  refine ⟨⟨[⟨true,s.regs.get .rcx,8⟩],?_,zero_word_grant a _ write⟩,
    ⟨[],rfl,by simp⟩,trivial⟩
  simp [zeroLimb,storeLimb,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr,Ea.offset,Size.bytes]

theorem fill_z_grants (s : Cpu) (a : Authority) (dst : Val) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (cursor : s.regs.get .rcx = dst+96#64)
    (write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (n : Nat) (bound : n ≤ 6) : DataGrants a (fillZ n) s := by
  induction n with
  | zero => trivial
  | succ k ih =>
    let t := execute (fillZ k) s
    have old := (fill_z s a dst live zero cursor write k (by omega)).1
    have small : k < 6 := by omega
    rw [fillZ,data_grants_append]
    refine ⟨ih (by omega),zero_limb_grants t a ?_⟩
    rw [old.cursor,show 96+8*k = 8*(k+12) by omega]
    exact write ⟨k+12,by omega⟩

#print axioms zero_limb_grants
#print axioms fill_z_grants
end Crypto.BlsG1Mul.Standard.X86_64
