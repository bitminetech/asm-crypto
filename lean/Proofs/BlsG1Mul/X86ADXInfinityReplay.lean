import Proofs.BlsG1Mul.X86ADXInfinity
import Proofs.BlsG1Mul.X86ADXOneReplay
import Proofs.BlsG1Mul.X86ADXZeroReplay

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.BlsG1Mul.Standard.X86_64 (infinity_value_canonical)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Add.ARM64 (stores_outside)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

theorem round_infinity_replay {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 213#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    (lo : (pointRegion (s.regs.get .rsp+144#64)).Valid)
    (hi : (pointRegion (s.regs.get .rsp+192#64)).Valid)
    (loAway : (pointRegion (s.regs.get .rsp+144#64)).Disjoint ⟨oneLiteral base,48⟩)
    (hiAway : (pointRegion (s.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 18, WriteWord auth (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    let a := execute (onePhase false) s
    let b := execute (onePhase true) a
    LinkedReplay (family base) auth s
      ((parentTrace (onePhase false) s ++ parentTrace (onePhase true) a) ++ parentTrace zeroPrep b)
      (roundInfinity s) ∧ RoundInfinityFacts base s (roundInfinity s) := by
  let a := execute (onePhase false) s
  let b := execute (onePhase true) a
  have entryPC : s.rip = base + (if false then 274#64 else 213#64) := pc
  have setupA := one_setup base s false live entryPC
  obtain ⟨pathA, factsA⟩ :=
    one_phase_replay s false live entryPC code authority pool lo loAway read (fun i => write ⟨i.val,by have := i.isLt; omega⟩)
  have regA : a.regs.get .rsp = s.regs.get .rsp :=
    (factsA.stable .rsp (by decide)).trans setupA.2.2.1
  have pcA : a.rip = base + (if true then 274#64 else 213#64) := by
    rw [factsA.pc, setupA.2.2.2.1, pc]
    change base + 213#64 + 15#64 + 46#64 = base + 274#64
    bv_omega
  have codeA := pathA.keeps_code ⟨authority.code, authority.separate⟩ code
  have up (i : Fin 6) : WriteWord auth (a.regs.get .rsp+192#64+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    let j : Fin 18 := ⟨i.val+6,by have := i.isLt; omega⟩
    have off : (192#64 : Val)+BitVec.ofNat 64 (8 * (i.val : Nat)) =
        144#64 + BitVec.ofNat 64 (8 * (j.val : Nat)) := by
      simp only [j]
      rw [Nat.mul_add, BitVec.ofNat_add]
      change 192#64 + BitVec.ofNat 64 (8 * (i.val : Nat)) =
        144#64 + (BitVec.ofNat 64 (8 * (i.val : Nat))+48#64)
      bv_omega
    rw [regA, BitVec.add_assoc, off, ← BitVec.add_assoc]
    exact write j
  obtain ⟨pathB, factsB⟩ := one_phase_replay a true factsA.live pcA codeA authority pool
    (by simpa only [regA] using hi) (by simpa only [regA] using hiAway) read up
  have setupB := one_setup base a true factsA.live pcA
  have regB : b.regs.get .rsp = s.regs.get .rsp :=
    (factsB.stable .rsp (by decide)).trans (setupB.2.2.1.trans regA)
  have pcB : b.rip = base + 335#64 := by
    rw [factsB.pc, setupB.2.2.2.1, pcA]
    change base + 274#64 + 15#64 + 46#64 = base + 335#64
    bv_omega
  have codeB := pathB.keeps_code ⟨authority.code, authority.separate⟩ codeA
  obtain ⟨pathZ, _⟩ := zero_prep_replay b pcB factsB.live codeB authority
    (fun i => by simpa only [regB] using write i)
  exact ⟨(pathA.append pathB).append pathZ, round_infinity_effect base s auth pc live pool lo hi loAway hiAway write⟩

theorem round_infinity_value {base : Val} {s t : Cpu}
    (facts : RoundInfinityFacts base s t)
    (valid : (pointRegion (s.regs.get .rsp+144#64)).Valid)
    (literal : (readWords (byteView s.mem) (oneLiteral base)).value = 2^384 % modulus) :
    pointValue (byteView t.mem) (s.regs.get .rsp+144#64) = coordinates (G1.zero : G1 Fp) :=
  infinity_value_canonical _ _ _ _ valid literal facts.memory

theorem round_infinity_frame {base : Val} {s t : Cpu} (facts : RoundInfinityFacts base s t)
    (valid : (pointRegion (s.regs.get .rsp+144#64)).Valid)
    (p : Val) (away : ¬(pointRegion (s.regs.get .rsp+144#64)).Contains p) :
    (byteView t.mem).cells p = (byteView s.mem).cells p := by
  rw [facts.memory]
  exact stores_outside valid _ _ _ away

#print axioms round_infinity_replay
#print axioms round_infinity_value
#print axioms round_infinity_frame
end Crypto.BlsG1Mul.Standard.X86_64.ADX
