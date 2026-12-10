import Proofs.BlsG1Mul.X86InfinityMemory
import Proofs.BlsG1Mul.X86ADXOnePhase

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (copyAddress copyValue WriteWord)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

def roundInfinity (s : Cpu) : Cpu :=
  execute zeroPrep (execute (onePhase true) (execute (onePhase false) s))

def literalValue (base : Val) (s : Cpu) (i : Nat) : Val :=
  (byteView s.mem).read64 (oneLiteral base+BitVec.ofNat 64 (8 * i))

structure RoundInfinityFacts (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 387#64
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  memory : byteView t.mem = storeWords (s.regs.get .rsp+144#64) (byteView s.mem) (infinityWrites (literalValue base s))

theorem round_infinity_effect (base : Val) (s : Cpu) (auth : Authority)
    (pc : s.rip = base + 213#64) (live : s.ms = none)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    (lo : (pointRegion (s.regs.get .rsp+144#64)).Valid)
    (hi : (pointRegion (s.regs.get .rsp+192#64)).Valid)
    (loAway : (pointRegion (s.regs.get .rsp+144#64)).Disjoint ⟨oneLiteral base,48⟩)
    (hiAway : (pointRegion (s.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩)
    (write : ∀ i : Fin 18, WriteWord auth (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8*(i.val : Nat)))) :
    RoundInfinityFacts base s (roundInfinity s) := by
  let a := execute (onePhase false) s
  let b := execute (onePhase true) a
  have entryPC : s.rip = base + (if false then 274#64 else 213#64) := pc
  have setupA := one_setup base s false live entryPC
  have partA := one_materialized base s false live entryPC pool lo loAway
  have pcA : a.rip = base + 274#64 := by
    rw [partA.pc, setupA.2.2.2.1, pc]
    simp only [show BitVec.ofNat 64 (8*6-(if 6 = 0 then 0 else 2)) = 46#64 by decide]
    bv_omega
  have stableA : a.regs.get .rsp = s.regs.get .rsp :=
    (partA.stable .rsp (by decide)).trans setupA.2.2.1
  have pcA' : a.rip = base + (if true then 274#64 else 213#64) := pcA
  have setupB := one_setup base a true partA.live pcA'
  have partB := one_materialized base a true partA.live pcA' pool
    (by simpa only [stableA] using hi) (by simpa only [stableA] using hiAway)
  have pcB : b.rip = base + 335#64 := by
    rw [partB.pc, setupB.2.2.2.1, pcA]
    change base + 274#64 + 15#64 + 46#64 = base + 335#64
    bv_omega
  have stableB : b.regs.get .rsp = s.regs.get .rsp :=
    (partB.stable .rsp (by decide)).trans (setupB.2.2.1.trans stableA)
  have setupZ := zero_setup b partB.live
  have partZ := zero_materialized b auth partB.live (fun i => by simpa only [stableB] using write i)
  have aMem : byteView a.mem =
      storeWords (s.regs.get .rsp+144#64) (byteView s.mem) (oneWrites (literalValue base s) 6) := by
    have sameValue : copyValue (execute (oneSetup false) s) = literalValue base s := by
      funext i
      unfold copyValue copyAddress literalValue
      rw [setupA.1, setupA.2.2.2.2.1]
    rw [partA.memory, setupA.2.1, sameValue, setupA.2.2.2.2.1]
    rfl
  have poolStable (i : Nat) (hi : i < 6) : literalValue base a i = literalValue base s i := by
    unfold literalValue
    rw [aMem]
    apply read64_eq_of_cells
    intro j
    apply stores_outside lo
    intro hit
    exact loAway _ ⟨hit, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ pool _ (by change 8 * i + j.val < 48; have := j.isLt; omega)⟩
  refine ⟨?_, partZ.live, ?_, ?_⟩
  · change (execute zeroPrep b).rip = _
    rw [partZ.pc, setupZ.2.2.2.1, pcB]
    change base + 335#64 + 10#64 + 42#64 = base + 387#64
    bv_omega
  · intro r nrax nrcx nrdx
    change (execute zeroPrep b).regs.get r = _
    rw [partZ.stable r nrcx]
    have stillZ : (execute zeroSetup b).regs.get r = b.regs.get r := by
      simp only [zeroSetup, execute, List.foldl_cons, List.foldl_nil, clearEax]
      rw [lea_reg _ _ _ _ _ partB.live, clear_register _ _ (by exact partB.live)]
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm nrax), Regs.get_set_ne _ _ _ _ (Ne.symm nrcx)]
    have stillOne (t : Cpu) (second : Bool) (running : t.ms = none) :
        (execute (oneSetup second) t).regs.get r = t.regs.get r := by
      cases second <;> simp (config := {decide := true}) [oneSetup,execute,lea_reg,step,Op.lockIllegal,Operand.locked,
        Cpu.stopped,running,Cpu.setReg,Cpu.setRip,Value.writeView_q,Regs.get_set_ne,Ne.symm nrcx,Ne.symm nrdx]
    exact stillZ.trans ((partB.stable r nrax).trans ((stillOne a true partA.live).trans
      ((partA.stable r nrax).trans (stillOne s false live))))
  · change byteView (execute zeroPrep b).mem = _
    rw [partZ.memory, setupZ.2.2.2.2.1, stableB]
    have bMem : byteView b.mem =
        storeWords (s.regs.get .rsp+192#64) (byteView a.mem) (oneWrites (literalValue base a) 6) := by
      have sameValue : copyValue (execute (oneSetup true) a) = literalValue base a := by
        funext i
        unfold copyValue copyAddress literalValue
        rw [setupB.1, setupB.2.2.2.2.1]
      rw [partB.memory, setupB.2.1, sameValue, setupB.2.2.2.2.1, stableA]
      rfl
    have sameWords : oneWrites (literalValue base a) 6 = oneWrites (literalValue base s) 6 := by
      simp only [oneWrites, poolStable 0 (by decide), poolStable 1 (by decide), poolStable 2 (by decide),
        poolStable 3 (by decide), poolStable 4 (by decide), poolStable 5 (by decide), Nat.reduceMod]
    rw [bMem, sameWords, show s.regs.get .rsp+192#64 = (s.regs.get .rsp+144#64)+48#64 by bv_omega,
      upper_one_writes _ _ _ _ (by decide), aMem]
    unfold infinityWrites
    rw [storeWords_append, storeWords_append]
#print axioms round_infinity_effect
end Crypto.BlsG1Mul.Standard.X86_64.ADX
