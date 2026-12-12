import Proofs.KzgRootsOfUnity.Qualified.X86Enter
import Proofs.KzgRootsOfUnity.Qualified.X86Exponent
import Proofs.KzgRootsOfUnity.Qualified.X86Resources

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
open Crypto.Poly1305.X86_64 (localAccesses)

private theorem one_data {a : Authority} {s : Cpu} {op : Instr} {access : DataAccess}
    (observed : rootAccesses s op = some [access]) (granted : DataPermitted a access) :
    DataGrants a [op] s :=
  ⟨⟨_, observed, fun _ hit => (List.mem_singleton.mp hit).symm ▸ granted⟩, trivial⟩

theorem load_word_data {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (r : GPR) (off pc : Nat) (pos : t.rip = base + BitVec.ofNat 64 pc)
    (forward : pc + 7 ≤ x86ExponentOffset + off) (inside : off + 8 ≤ 32) :
    DataGrants c.authority [loadWord r off pc] t := by
  have placement : t.rip + 7#64 + BitVec.ofNat 64 (x86ExponentOffset + off - pc - 7) =
      poolAddress base + BitVec.ofNat 64 off := by
    have delta : pc + 7 + (x86ExponentOffset + off - pc - 7) = x86ExponentOffset + off := by omega
    change t.rip + BitVec.ofNat 64 7 + _ = _
    simp only [pos, poolAddress, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc, delta]
  have listed : exponentPool base ∈ fixedRegions base s := by simp [fixedRegions]
  have allowed := region_data c.authority (exponentPool base) (c.fixedValid _ listed) false
    (c.fixed_read listed) off 8 (by exact inside)
  apply one_data (access := ⟨false, poolAddress base + BitVec.ofNat 64 off, 8⟩) _ allowed
  simp [rootAccesses, isPure, loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, placement]

theorem store_word_data {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (r : GPR) (off width : Nat) (sp : t.regs.get .rsp = locals s) (inside : off + 8 ≤ 32) :
    DataGrants c.authority [storeWord r off width] t := by
  have place : (stackArea s).base + BitVec.ofNat 64 208 = locals s :=
    congrArg Region.base (exponent_slice s).symm
  have granted := stack_data c true (208 + off) 8 (by omega)
  have target : t.regs.get .rsp + BitVec.ofNat 64 off = (stackArea s).base + BitVec.ofNat 64 (208 + off) := by
    rw [sp, ← place, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply one_data (access := ⟨true, t.regs.get .rsp + BitVec.ofNat 64 off, 8⟩) _ (target.symm ▸ granted)
  simp [rootAccesses, isPure, storeWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem call_data {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (delta : Int) (site : Nat) (sp : t.regs.get .rsp = locals s) :
    DataGrants c.authority [nearCall delta site] t := by
  have target : t.regs.get .rsp - 8#64 = (stackArea s).base + BitVec.ofNat 64 200 := by
    rw [sp]
    exact congrArg Region.base (linkage_slice s)
  have allowed := stack_data c true 200 8 (by decide)
  apply one_data (access := ⟨true, t.regs.get .rsp - 8#64, 8⟩) _ (target.symm ▸ allowed)
  rfl

theorem exponent_fragments :
    Wrapper.roots.checkFragment 0x18 exponentLoads = true ∧
    Wrapper.roots.checkFragment 0x34 exponentShift = true ∧
    Wrapper.roots.checkFragment 0x43 exponentStores = true ∧
    Wrapper.roots.checkFragment 0x56 (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) = true := by
  decide +kernel

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
