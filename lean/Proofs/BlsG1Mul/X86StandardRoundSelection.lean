import Proofs.BlsG1Mul.X86StandardRoundResources

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Add.Standard.X86_64 (point_agrees)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (G1 Fp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

structure StablePhase (s t : Cpu) : Prop where
  sp : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr →
    (byteView t.mem).cells addr = (byteView s.mem).cells addr

theorem StablePhase.trans {s t u : Cpu} (a : StablePhase s t) (b : StablePhase t u) : StablePhase s u := by
  refine ⟨b.sp.trans a.sp,fun i => (b.saved i).trans (a.saved i),?_⟩
  intro p away
  exact (b.frame p (by rwa [a.sp])).trans (a.frame p away)

theorem StablePhase.point {s t : Cpu} (f : StablePhase s t) : t.regs.get .rbp = s.regs.get .rbp := f.saved 1
theorem StablePhase.scalar {s t : Cpu} (f : StablePhase s t) : t.regs.get .r13 = s.regs.get .r13 := f.saved 3
theorem StablePhase.counter {s t : Cpu} (f : StablePhase s t) : t.regs.get .r12 = s.regs.get .r12 := f.saved 2

theorem ChildPost.stablePhase {s t : Cpu} {next dst : Val} {p : G1 Fp} (f : ChildPost s t next dst p) :
    StablePhase s t := ⟨f.sp,f.saved,f.frame⟩

theorem saved_not_temp (i : Fin 6) :
    savedReg i ≠ .rax ∧ savedReg i ≠ .rcx ∧ savedReg i ≠ .rdx ∧ savedReg i ≠ .r8 := by
  revert i
  decide +kernel

structure ChosenPhase (base : Val) (s t : Cpu) (i : Fin 256) (p q : G1 Fp) : Prop where
  pc : t.rip = base+458#64
  live : t.ms = none
  stable : StablePhase s t
  choice : pointValue (byteView t.mem) (s.regs.get .rsp+144#64) =
    coordinates (if (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val then p else G1.zero)
  doubled : pointValue (byteView t.mem) (s.regs.get .rsp+288#64) = coordinates q

private theorem temporary_preserved {s t : Cpu}
    (valid : (childWorkspace (s.regs.get .rsp)).Valid)
    (frame : ∀ p, ¬(pointRegion (s.regs.get .rsp+144#64)).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) :
    pointValue (byteView t.mem) (s.regs.get .rsp+288#64) =
      pointValue (byteView s.mem) (s.regs.get .rsp+288#64) :=
  point_agrees _ _ _ (workspace_regions_valid _ valid).2.2.2.2.2
    (fun p hit => frame p (fun selected => (workspace_regions_disjoint _ valid).2.2.2.2.2.2.2.2.2.2.2.2 p ⟨selected,hit⟩))

theorem select_after_infinity {base : Val} {auth : Authority} (s : Cpu) (i : Fin 256)
    (entry : Site base auth s 213#64)
    (res : RoundResources base auth s)
    (idx : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (p q : G1 Fp) (value : pointValue (byteView s.mem) (s.regs.get .rbp) = coordinates p)
    (doubled : pointValue (byteView s.mem) (s.regs.get .rsp+288#64) = coordinates q) :
    LinkedReplay (family base) auth s (roundInfinityTrace s ++ preparedSelectorTrace (roundInfinity s))
      (preparedSelector (roundInfinity s)) ∧
    ChosenPhase base s (preparedSelector (roundInfinity s)) i p q := by
  let u := roundInfinity s
  let t := preparedSelector u
  obtain ⟨pv,lo,hi,loAway,hiAway,read,write⟩ := infinity_access base res
  obtain ⟨first,init⟩ := round_infinity_replay s entry.pc entry.live entry.code entry.access pv lo hi loAway hiAway read write
  have value0 : pointValue (byteView u.mem) (s.regs.get .rsp+144#64) = coordinates (G1.zero : G1 Fp) :=
    round_infinity_value init lo (by
      have literal := congrArg Region.base (one_literal_is_child_pool base)
      change (BlsG1Add.Standard.X86_64.oneRegion (addBase base)).base = oneLiteral base at literal
      simpa only [← literal] using res.addPool.one)
  have frameI := round_infinity_frame init lo
  have stableI : StablePhase s u := ⟨init.stable .rsp (by decide) (by decide) (by decide),
    fun j => init.stable _ (saved_not_temp j).1 (saved_not_temp j).2.1 (saved_not_temp j).2.2.1,
    fun a away => frameI a (fun hit => away ((workspace_regions_inside _ res.work.valid).2.2.2.2.1 a hit))⟩
  have resU := resources_move res stableI.sp stableI.point stableI.scalar stableI.frame
  have right := selected_access base resU
  have dst := (workspace_regions_valid _ resU.work.valid).2.2.2.2.1
  have sep : (pointRegion (u.regs.get .rsp+144#64)).Disjoint (pointRegion (u.regs.get .rbp)) :=
    fun p h => resU.pointAway p ⟨(workspace_regions_inside _ resU.work.valid).2.2.2.2.1 p h.1,h.2⟩
  have canon : canonical (base+415#64) = true := resU.canonical 415 (by decide +kernel)
  obtain ⟨second,chosen⟩ := prepared_selector u i init.pc init.live (stableI.counter.trans idx)
    resU.code resU.codeAccess (scalar_access base resU i) canon right dst resU.pointValid sep
  have stableS : StablePhase u t := ⟨chosen.sp,
    fun j => chosen.stable _ (saved_not_temp j).1 (saved_not_temp j).2.1 (saved_not_temp j).2.2.1 (saved_not_temp j).2.2.2,
    fun a away => chosen.frame a (fun hit => away ((workspace_regions_inside _ resU.work.valid).2.2.2.2.1 a hit))⟩
  have keepP := (point_preserved res stableI.point stableI.frame).trans value
  have keepK := scalar_preserved res stableI.scalar stableI.frame
  refine ⟨first.append second,⟨chosen.pc,chosen.live,stableI.trans stableS,?_,?_⟩⟩
  · let k := (readLimbs s.mem (s.regs.get .r13)).value
    change pointValue (byteView t.mem) (s.regs.get .rsp+144#64) =
      coordinates (if k.testBit i.val then p else G1.zero)
    have h := chosen.value
    rw [keepK] at h
    have h' : pointValue (byteView t.mem) (s.regs.get .rsp+144#64) =
        pointValue (byteView u.mem) (if k.testBit i.val then u.regs.get .rbp else u.regs.get .rsp+144#64) := by
      simpa only [stableI.sp, k] using h
    rw [h']
    by_cases bit : k.testBit i.val = true
    · simpa only [if_pos bit] using keepP
    · have zeroAfter := value0
      rw [← stableI.sp] at zeroAfter
      simpa only [if_neg bit] using zeroAfter
  · change pointValue (byteView t.mem) (s.regs.get .rsp+288#64) = coordinates q
    have h := temporary_preserved resU.work.valid chosen.frame
    have a : pointValue (byteView t.mem) (s.regs.get .rsp+288#64) =
        pointValue (byteView u.mem) (s.regs.get .rsp+288#64) := by simpa only [stableI.sp] using h
    exact a.trans ((temporary_preserved res.work.valid frameI).trans doubled)

theorem selection_public {base : Val} {authS authT : Authority} {s t : Cpu} (i : Fin 256)
    (siteS : Site base authS s 213#64) (siteT : Site base authT t 213#64)
    (resS : RoundResources base authS s) (resT : RoundResources base authT t)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (idxT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (point : s.regs.get .rbp = t.regs.get .rbp)
    (scalar : s.regs.get .r13 = t.regs.get .r13) :
    roundInfinityTrace s ++ preparedSelectorTrace (roundInfinity s) =
      roundInfinityTrace t ++ preparedSelectorTrace (roundInfinity t) := by
  obtain ⟨pvS,loS,hiS,loAwayS,hiAwayS,_,wrS⟩ := infinity_access base resS
  obtain ⟨pvT,loT,hiT,loAwayT,hiAwayT,_,wrT⟩ := infinity_access base resT
  have front := round_infinity_public siteS.pc siteT.pc siteS.live siteT.live sp pvS loS hiS loAwayS hiAwayS wrS wrT
  let u := roundInfinity s
  let v := roundInfinity t
  have s' := round_infinity_effect base s authS siteS.pc siteS.live pvS loS hiS loAwayS hiAwayS wrS
  have t' := round_infinity_effect base t authT siteT.pc siteT.live pvT loT hiT loAwayT hiAwayT wrT
  have keepS : StablePhase s u := ⟨s'.stable .rsp (by decide) (by decide) (by decide),
    fun j => s'.stable _ (saved_not_temp j).1 (saved_not_temp j).2.1 (saved_not_temp j).2.2.1,
    fun a away => round_infinity_frame s' loS a (fun hit => away ((workspace_regions_inside _ resS.work.valid).2.2.2.2.1 a hit))⟩
  have keepT : StablePhase t v := ⟨t'.stable .rsp (by decide) (by decide) (by decide),
    fun j => t'.stable _ (saved_not_temp j).1 (saved_not_temp j).2.1 (saved_not_temp j).2.2.1,
    fun a away => round_infinity_frame t' loT a (fun hit => away ((workspace_regions_inside _ resT.work.valid).2.2.2.2.1 a hit))⟩
  have ru := resources_move resS keepS.sp keepS.point keepS.scalar keepS.frame
  have rv := resources_move resT keepT.sp keepT.point keepT.scalar keepT.frame
  have tail := prepared_trace_public u v i s'.pc t'.pc s'.live t'.live (keepS.counter.trans idxS) (keepT.counter.trans idxT)
    ru.code rv.code ru.codeAccess rv.codeAccess (scalar_access base ru i) (scalar_access base rv i)
    (ru.canonical 415 (by decide +kernel)) (selected_access base ru) (selected_access base rv)
    (keepS.sp.trans (sp.trans keepT.sp.symm)) (keepS.point.trans (point.trans keepT.point.symm))
    (keepS.scalar.trans (scalar.trans keepT.scalar.symm))
  change preparedSelectorTrace u = preparedSelectorTrace v at tail
  rw [front,tail]

#print axioms select_after_infinity
#print axioms selection_public
end Crypto.BlsG1Mul.Standard.X86_64
