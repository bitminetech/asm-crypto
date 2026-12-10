import Proofs.BlsG1Mul.X86BoundaryInit
import Proofs.BlsG1Mul.X86StandardInfinity

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (copyAddress copyValue ReadWord WriteWord)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def boundaryInfinityCode (site : InfinitySite) :=
  (boundaryOne site false ++ boundaryOne site true) ++ boundaryZero site

structure BoundaryInfinityFacts (base : Val) (site : InfinitySite) (s t : Cpu) : Prop where
  pc : t.rip = base+BitVec.ofNat 64 (boundaryEndPC site)
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  memory : byteView t.mem = storeWords (s.regs.get .rsp+boundaryDestination site) (byteView s.mem)
    (infinityWrites (literalValue base s))

theorem boundary_infinity_data (base : Val) (s : Cpu) (auth : Authority) (site : InfinitySite)
    (pc : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site false)) (live : s.ms = none)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    {dst : Val} (destination : dst = s.regs.get .rsp+boundaryDestination site)
    (lo : (pointRegion dst).Valid) (hi : (pointRegion (dst+48#64)).Valid)
    (loAway : (pointRegion dst).Disjoint ⟨oneLiteral base,48⟩)
    (hiAway : (pointRegion (dst+48#64)).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat))))
    (write : ∀ i : Fin 18, WriteWord auth (dst+BitVec.ofNat 64 (8*(i.val : Nat)))) :
    DataGrants auth (boundaryInfinityCode site) s ∧
      BoundaryInfinityFacts base site s (execute (boundaryInfinityCode site) s) := by
  let a := execute (boundaryOne site false) s
  let b := execute (boundaryOne site true) a
  have setupA := boundary_one_setup base s site false live pc
  obtain ⟨grantsA, partA⟩ := boundary_one_data base auth s site false live pc pool
    (by simpa only [Bool.false_eq_true, if_false, BitVec.add_zero] using destination)
    lo loAway read (fun i => write ⟨i.val,by have := i.isLt; omega⟩)
  have pcA : a.rip = base+BitVec.ofNat 64 (boundaryOnePC site true) := by
    rw [partA.pc, setupA.2.2.1, pc]
    cases site <;> simp only [BitVec.add_assoc] <;> rfl
  have stableA : a.regs.get .rsp = s.regs.get .rsp :=
    (partA.stable .rsp (by decide)).trans (setupA.2.2.2.2.2 .rsp (by decide) (by decide))
  have upper : dst+48#64 = a.regs.get .rsp+boundaryDestination site+
      (if true then 48#64 else 0#64) := by simp [stableA,destination]
  have up (i : Fin 6) : WriteWord auth (dst+48#64+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    let j : Fin 18 := ⟨i.val+6,by have := i.isLt; omega⟩
    have off : (48#64 : Val)+BitVec.ofNat 64 (8 * (i.val : Nat)) =
        BitVec.ofNat 64 (8 * (j.val : Nat)) := by
      rw [← BitVec.ofNat_add]
      congr 1
      simp only [j]
      omega
    rw [BitVec.add_assoc,off]
    exact write j
  have setupB := boundary_one_setup base a site true partA.live pcA
  obtain ⟨grantsB, partB⟩ := boundary_one_data base auth a site true partA.live pcA pool upper hi hiAway read up
  have pcB : b.rip = base+BitVec.ofNat 64 (boundaryZeroPC site) := by
    rw [partB.pc,setupB.2.2.1,pcA]
    cases site <;> simp only [BitVec.add_assoc] <;> rfl
  have stableB : b.regs.get .rsp = s.regs.get .rsp :=
    (partB.stable .rsp (by decide)).trans ((setupB.2.2.2.2.2 .rsp (by decide) (by decide)).trans stableA)
  have setupZ := boundary_zero_setup b site partB.live
  obtain ⟨grantsZ,partZ⟩ := boundary_zero_data b auth site partB.live
    (fun i => by simpa only [stableB,← destination] using write i)
  have aMem : byteView a.mem = storeWords dst (byteView s.mem) (oneWrites (literalValue base s) 6) := by
    have sameValue : copyValue (execute (boundaryOneSetup site false) s) = literalValue base s := by
      funext i
      unfold copyValue copyAddress literalValue
      rw [setupA.1,setupA.2.2.2.1]
    rw [partA.memory,setupA.2.1,sameValue,setupA.2.2.2.1, destination]
    simp only [Bool.false_eq_true,if_false,BitVec.add_zero]
  have poolStable (i : Nat) (small : i < 6) : literalValue base a i = literalValue base s i := by
    unfold literalValue
    rw [aMem]
    apply read64_eq_of_cells
    intro j
    apply stores_outside lo
    intro hit
    exact loAway _ ⟨hit, by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ pool _ (by change 8 * i + j.val < 48; have := j.isLt; omega)⟩
  refine ⟨?_,?_⟩
  · rw [boundaryInfinityCode,data_grants_append,data_grants_append,execute_append]
    exact ⟨⟨grantsA,grantsB⟩,grantsZ⟩
  · simp only [boundaryInfinityCode,execute_append]
    refine ⟨?_,partZ.live,?_,?_⟩
    · rw [partZ.pc,setupZ.2.2.1,pcB]
      cases site <;> simp only [BitVec.add_assoc] <;> rfl
    · intro r nrax nrcx nrdx
      rw [partZ.stable r nrcx]
      exact (setupZ.2.2.2.2.2 r nrcx nrax).trans ((partB.stable r nrax).trans
        ((setupB.2.2.2.2.2 r nrcx nrdx).trans ((partA.stable r nrax).trans
          (setupA.2.2.2.2.2 r nrcx nrdx))))
    · rw [partZ.memory,setupZ.2.2.2.1,stableB,← destination]
      have bMem : byteView b.mem =
          storeWords (dst+48#64) (byteView a.mem) (oneWrites (literalValue base a) 6) := by
        have sameValue : copyValue (execute (boundaryOneSetup site true) a) = literalValue base a := by
          funext i
          unfold copyValue copyAddress literalValue
          rw [setupB.1,setupB.2.2.2.1]
        rw [partB.memory,setupB.2.1,sameValue,setupB.2.2.2.1,← upper]
      have sameWords : oneWrites (literalValue base a) 6 = oneWrites (literalValue base s) 6 := by
        simp only [oneWrites,poolStable 0 (by decide),poolStable 1 (by decide),poolStable 2 (by decide),
          poolStable 3 (by decide),poolStable 4 (by decide),poolStable 5 (by decide),Nat.reduceMod]
      rw [bMem,sameWords,upper_one_writes _ _ _ _ (by decide),aMem]
      unfold infinityWrites
      rw [storeWords_append,storeWords_append]

set_option maxHeartbeats 12000000 in
theorem boundary_infinity_checked (site : InfinitySite) :
    checkFragment (boundaryOnePC site false) (boundaryInfinityCode site) = true ∧
    ADX.checkFragment (boundaryOnePC site false) (boundaryInfinityCode site) = true := by
  cases site <;> decide +kernel

theorem boundary_infinity_value {base : Val} {site : InfinitySite} {s t : Cpu}
    (facts : BoundaryInfinityFacts base site s t)
    (valid : (pointRegion (s.regs.get .rsp+boundaryDestination site)).Valid)
    (literal : (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (oneLiteral base)).value = 2^384 % Crypto.BlsFpNeg.modulus) :
    Crypto.BlsG1Double.pointValue (byteView t.mem) (s.regs.get .rsp+boundaryDestination site) =
      Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.zero : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) :=
  infinity_value_canonical _ _ _ _ valid literal facts.memory

theorem boundary_infinity_frame {base : Val} {site : InfinitySite} {s t : Cpu}
    (facts : BoundaryInfinityFacts base site s t)
    (valid : (pointRegion (s.regs.get .rsp+boundaryDestination site)).Valid)
    (addr : Val) (away : ¬(pointRegion (s.regs.get .rsp+boundaryDestination site)).Contains addr) :
    (byteView t.mem).cells addr = (byteView s.mem).cells addr := by
  rw [facts.memory]
  exact stores_outside valid _ _ _ away

#print axioms boundary_infinity_checked
#print axioms boundary_infinity_value
#print axioms boundary_infinity_frame
#print axioms boundary_infinity_data
end Crypto.BlsG1Mul.Standard.X86_64
