import Proofs.BlsG1Mul.X86ZeroGrants
import Proofs.BlsG1Mul.X86ADXZeroPrep

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord ZFacts)
open Crypto.BlsG1Mul.Standard.X86_64 (fill_z_grants)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem zero_prep_replay {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 335#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (write : ∀ i : Fin 18, WriteWord auth (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    LinkedReplay (family base) auth s (parentTrace zeroPrep s) (execute zeroPrep s) ∧
      ZFacts (execute zeroSetup s) (execute zeroPrep s) (s.regs.get .rsp+144#64) 6 := by
  have setup := zero_setup s live
  have facts := zero_materialized s auth live write
  have grant : DataGrants auth zeroPrep s := by
    rw [zeroPrep,data_grants_append]
    refine ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩
    exact fill_z_grants (execute zeroSetup s) auth (s.regs.get .rsp+144#64) setup.2.2.2.2.2 setup.2.1
      (by rw [setup.1]; bv_omega) write 6 (by decide)
  exact ⟨fragment_replay zero_image.2 pc code authority grant facts.live,facts⟩

#print axioms zero_prep_replay
end Crypto.BlsG1Mul.Standard.X86_64.ADX
