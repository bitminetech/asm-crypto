import Proofs.BlsG1Mul.X86BoundaryCode
import Proofs.BlsG1Mul.X86InfinityMemory
import Proofs.BlsG1Mul.X86OneCopyGrants

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord clearEax clear_register fillZ fill_z ZFacts)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

def boundaryDestination : InfinitySite → Val
  | .entry => 0#64
  | .finish => 144#64

def boundaryOnePC : InfinitySite → Bool → Nat
  | .entry, false => 26
  | .entry, true => 83
  | .finish, false => 493
  | .finish, true => 554

def boundaryOneBytes : InfinitySite → Bool → Val
  | .entry, false => 11#64
  | .entry, true => 12#64
  | .finish, _ => 15#64

theorem boundary_one_setup (base : Val) (s : Cpu) (site : InfinitySite) (upper : Bool)
    (live : s.ms = none) (pc : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site upper)) :
    let t := execute (boundaryOneSetup site upper) s
    t.regs.get .rcx = oneLiteral base ∧
    t.regs.get .rdx = s.regs.get .rsp+boundaryDestination site+(if upper then 48#64 else 0#64) ∧
    t.rip = s.rip+boundaryOneBytes site upper ∧ t.mem = s.mem ∧ t.ms = none ∧
    (∀ r : GPR, r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r) := by
  cases site <;> cases upper <;>
    simp (config := {decide := true}) [boundaryOneSetup,oneLiteral,boundaryOnePC,boundaryDestination,boundaryOneBytes,
      execute,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,
      Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,pc,BitVec.add_assoc,fromReg,Scale.toVal] <;>
    first | bv_omega | (intro r h₁ h₂; repeat first | rw [Regs.get_set_ne _ _ _ _ (Ne.symm h₂)] | rw [Regs.get_set_ne _ _ _ _ (Ne.symm h₁)])

theorem boundary_one_data (base : Val) (a : Authority) (s : Cpu) (site : InfinitySite) (upper : Bool)
    (live : s.ms = none) (pc : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site upper))
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    {dst : Val} (destination : dst = s.regs.get .rsp+boundaryDestination site+(if upper then 48#64 else 0#64))
    (valid : (pointRegion dst).Valid)
    (apart : (pointRegion dst).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord a (oneLiteral base+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord a (dst+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    DataGrants a (boundaryOne site upper) s ∧
      CopyFacts (execute (boundaryOneSetup site upper) s) (execute (boundaryOne site upper) s) 6 := by
  have setup := boundary_one_setup base s site upper live pc
  have pv : (⟨(execute (boundaryOneSetup site upper) s).regs.get .rcx,48⟩ : Region).Valid := by
    rw [setup.1]; exact pool
  have dv : (pointRegion ((execute (boundaryOneSetup site upper) s).regs.get .rdx)).Valid := by
    rw [setup.2.1,← destination]; exact valid
  have ap : (pointRegion ((execute (boundaryOneSetup site upper) s).regs.get .rdx)).Disjoint
      ⟨(execute (boundaryOneSetup site upper) s).regs.get .rcx,48⟩ := by
    rw [setup.1,setup.2.1,← destination]; exact apart
  have rd i : ReadWord a ((execute (boundaryOneSetup site upper) s).regs.get .rcx+
      BitVec.ofNat 64 (8 * Fin.val (n := 6) i)) := by rw [setup.1]; exact read i
  have wr i : WriteWord a ((execute (boundaryOneSetup site upper) s).regs.get .rdx+
      BitVec.ofNat 64 (8 * Fin.val (n := 6) i)) := by rw [setup.2.1,← destination]; exact write i
  have grants := copy_one_grants (execute (boundaryOneSetup site upper) s) a setup.2.2.2.2.1 pv dv ap rd wr 6 (by decide)
  have effect := copy_one (execute (boundaryOneSetup site upper) s) setup.2.2.2.2.1 pv dv ap 6 (by decide)
  refine ⟨?_,by simpa only [boundaryOne,execute_append] using effect⟩
  rw [boundaryOne,data_grants_append]
  refine ⟨?_,grants⟩
  cases site <;> cases upper <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

def boundaryZeroPC : InfinitySite → Nat
  | .entry => 141
  | .finish => 615

def boundaryEndPC : InfinitySite → Nat
  | .entry => 190
  | .finish => 667

def boundaryZeroBytes : InfinitySite → Val
  | .entry => 7#64
  | .finish => 10#64

theorem boundary_zero_setup (s : Cpu) (site : InfinitySite) (live : s.ms = none) :
    let t := execute (boundaryZeroSetup site) s
    t.regs.get .rcx = s.regs.get .rsp+boundaryDestination site+96#64 ∧ t.regs.get .rax = 0#64 ∧
    t.rip = s.rip+boundaryZeroBytes site ∧ t.mem = s.mem ∧ t.ms = none ∧
    (∀ r : GPR, r ≠ .rcx → r ≠ .rax → t.regs.get r = s.regs.get r) := by
  cases site <;>
    simp (config := {decide := true}) [boundaryZeroSetup,boundaryDestination,boundaryZeroBytes,
      execute,lea_reg,clearEax,clear_register,Regs.get_set_ne,Regs.get_set_same,live,BitVec.add_assoc] <;>
    intro r h₁ h₂ <;> repeat first | rw [Regs.get_set_ne _ _ _ _ (Ne.symm h₂)] | rw [Regs.get_set_ne _ _ _ _ (Ne.symm h₁)]

theorem boundary_zero_data (s : Cpu) (a : Authority) (site : InfinitySite)
    (live : s.ms = none)
    (write : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp+boundaryDestination site+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    DataGrants a (boundaryZero site) s ∧
      ZFacts (execute (boundaryZeroSetup site) s) (execute (boundaryZero site) s)
        (s.regs.get .rsp+boundaryDestination site) 6 := by
  have setup := boundary_zero_setup s site live
  have fill := fill_z (execute (boundaryZeroSetup site) s) a (s.regs.get .rsp+boundaryDestination site)
    setup.2.2.2.2.1 setup.2.1 setup.1 write 6 (by decide)
  refine ⟨?_,by simpa only [boundaryZero,execute_append] using fill.1⟩
  rw [boundaryZero,data_grants_append]
  refine ⟨?_,fill.2⟩
  cases site <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

#print axioms boundary_one_setup
#print axioms boundary_one_data
#print axioms boundary_zero_setup
#print axioms boundary_zero_data
end Crypto.BlsG1Mul.Standard.X86_64
