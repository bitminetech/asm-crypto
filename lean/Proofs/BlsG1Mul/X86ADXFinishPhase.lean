import Proofs.BlsG1Mul.X86BoundaryReplay
import Proofs.BlsG1Mul.X86ADXLoopPair
import Proofs.BlsG1Mul.X86ADXFinalPair

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Mul.Standard.X86_64 (workspace_regions_valid workspace_regions_inside childWorkspace)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 19000
set_option maxHeartbeats 450000

theorem final_output_move {base : Val} {auth : Authority} {s t : Cpu} (out : AddChild.FinalOutput base auth s)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (rbx : t.regs.get .rbx = s.regs.get .rbx) :
    AddChild.FinalOutput base auth t := by
  refine ⟨rbx.symm ▸ out.valid,rbx.symm ▸ out.aligned,?_,?_,?_,?_,?_⟩
  · simpa only [rbx] using out.write
  · simpa only [sp,rbx] using out.workspace
  · simpa only [rbx] using out.code
  · simpa only [rbx] using out.pool
  · simpa only [rbx] using out.one


theorem finish_infinity_pair {base : Val} {a b : Authority} (s t : Cpu)
    (siteS : Site base a s 493#64) (siteT : Site base b t 493#64)
    (resS : RoundResources base a s) (resT : RoundResources base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    let x := execute (boundaryInfinityCode .finish) s
    let y := execute (boundaryInfinityCode .finish) t
    ∃ events, LinkedReplay (family base) a s events x ∧ LinkedReplay (family base) b t events y ∧
      BoundaryInfinityFacts base .finish s x ∧ BoundaryInfinityFacts base .finish t y ∧
      pointValue (byteView x.mem) (s.regs.get .rsp+144#64) = coordinates (G1.zero : G1 Fp) ∧
      pointValue (byteView y.mem) (t.regs.get .rsp+144#64) = coordinates (G1.zero : G1 Fp) ∧ events.length = (boundaryInfinityCode .finish).length := by
  obtain ⟨poolS,loS,hiS,awayS,apartS,readS,writeS⟩ := infinity_access base resS
  obtain ⟨poolT,loT,hiT,awayT,apartT,readT,writeT⟩ := infinity_access base resT
  have highS : s.regs.get .rsp+144#64+48#64 = s.regs.get .rsp+192#64 := by bv_omega
  have highT : t.regs.get .rsp+144#64+48#64 = t.regs.get .rsp+192#64 := by bv_omega
  have poolSame : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).base =
      Crypto.BlsG1Mul.Standard.X86_64.oneLiteral base := by
    change base + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.x86ADXAddDelta + 67528#64 = base + 63304#64
    rw [BitVec.add_assoc]
    rfl
  have literalS := resS.addPool.one
  have literalT := resT.addPool.one
  rw [poolSame] at literalS literalT
  obtain ⟨pathS,factsS⟩ := infinity_replay s .finish siteS.pc siteS.live siteS.code siteS.access poolS rfl
    loS (highS.symm ▸ hiS) awayS (highS.symm ▸ apartS) readS writeS
  obtain ⟨pathT,factsT⟩ := infinity_replay t .finish siteT.pc siteT.live siteT.code siteT.access poolT rfl
    loT (highT.symm ▸ hiT) awayT (highT.symm ▸ apartT) readT writeT
  have ev := boundary_infinity_public (a := a) (b := b) .finish siteS.pc siteT.pc siteS.live siteT.live sp
    poolS rfl loS (highS.symm ▸ hiS) awayS (highS.symm ▸ apartS) readS readT writeS (by simpa only [sp] using writeT)
  let e := Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode .finish) s
  let y := execute (boundaryInfinityCode .finish) t
  have pathT' : LinkedReplay (family base) b t e y :=
    Eq.mp (congrArg (fun z : List Event => LinkedReplay (family base) b t z y) ev.symm) pathT
  refine ⟨e,pathS,pathT',factsS,factsT,?_,?_,parent_trace_length _ _⟩
  · exact @boundary_infinity_value base .finish s (execute (boundaryInfinityCode .finish) s) factsS loS literalS
  · exact @boundary_infinity_value base .finish t (execute (boundaryInfinityCode .finish) t) factsT loT literalT

theorem finish_pair {base : Val} {a b : Authority} (s t : Cpu) (p q : G1 Fp)
    (siteS : Site base a s 493#64) (siteT : Site base b t 493#64)
    (resS : RoundResources base a s) (resT : RoundResources base b t)
    (outS : AddChild.FinalOutput base a s) (outT : AddChild.FinalOutput base b t)
    (valS : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates p)
    (valT : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates q)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (rbx : s.regs.get .rbx = t.regs.get .rbx) :
    ∃ x y events, LinkedReplay (family base) a s events x ∧ LinkedReplay (family base) b t events y ∧
      FinalChildPost s x (base+687#64) (p.add G1.zero) ∧ FinalChildPost t y (base+687#64) (q.add G1.zero) ∧
      events.length = (boundaryInfinityCode .finish).length + finalSiteCount := by
  let u := execute (boundaryInfinityCode .finish) s
  let v := execute (boundaryInfinityCode .finish) t
  obtain ⟨e,pathS,pathT,fs,ft,zeroS,zeroT,lenHead⟩ := finish_infinity_pair s t siteS siteT resS resT sp
  have us := fs.stable .rsp (by decide) (by decide) (by decide)
  have vs := ft.stable .rsp (by decide) (by decide) (by decide)
  have ud := fs.stable .rbx (by decide) (by decide) (by decide)
  have vd := ft.stable .rbx (by decide) (by decide) (by decide)
  have sv := workspace_regions_valid _ resS.work.valid
  have tv := workspace_regions_valid _ resT.work.valid
  have sf := @boundary_infinity_frame base .finish s u fs sv.2.2.2.2.1
  have tf := @boundary_infinity_frame base .finish t v ft tv.2.2.2.2.1
  have sf' (addr : Val) (away : ¬(childWorkspace (s.regs.get .rsp)).Contains addr) :
      (byteView u.mem).cells addr = (byteView s.mem).cells addr :=
    sf addr (fun h => away ((workspace_regions_inside _ resS.work.valid).2.2.2.2.1 addr h))
  have tf' (addr : Val) (away : ¬(childWorkspace (t.regs.get .rsp)).Contains addr) :
      (byteView v.mem).cells addr = (byteView t.mem).cells addr :=
    tf addr (fun h => away ((workspace_regions_inside _ resT.work.valid).2.2.2.2.1 addr h))
  have su := resources_move resS us (fs.stable .rbp (by decide) (by decide) (by decide))
    (fs.stable .r13 (by decide) (by decide) (by decide)) sf'
  have tt := resources_move resT vs (ft.stable .rbp (by decide) (by decide) (by decide))
    (ft.stable .r13 (by decide) (by decide) (by decide)) tf'
  have ua : pointValue (byteView u.mem) (u.regs.get .rsp) = coordinates p := by
    rw [us]
    refine (Crypto.BlsG1Add.Standard.X86_64.ADX.point_agrees _ _ _ sv.2.2.2.1 ?_).trans valS
    exact fun addr h => sf addr fun h' => (workspace_regions_disjoint _ resS.work.valid).2.2.2.2.2.2.2.2.2.2.1 addr ⟨h,h'⟩
  have va : pointValue (byteView v.mem) (v.regs.get .rsp) = coordinates q := by
    rw [vs]
    refine (Crypto.BlsG1Add.Standard.X86_64.ADX.point_agrees _ _ _ tv.2.2.2.1 ?_).trans valT
    exact fun addr h => tf addr fun h' => (workspace_regions_disjoint _ resT.work.valid).2.2.2.2.2.2.2.2.2.2.1 addr ⟨h,h'⟩
  have uz : pointValue (byteView u.mem) (u.regs.get .rsp+144#64) = coordinates (G1.zero : G1 Fp) := by rw [us]; exact zeroS
  have vz : pointValue (byteView v.mem) (v.regs.get .rsp+144#64) = coordinates (G1.zero : G1 Fp) := by rw [vs]; exact zeroT
  obtain ⟨x,y,tail,pathU,pathV,xPost,yPost,lenTail⟩ := AddChild.final_pair u v p G1.zero q G1.zero
    (su.site fs.pc fs.live) (tt.site ft.pc ft.live) su.addImage tt.addImage
    (final_output_move outS us ud) (final_output_move outT vs vd) su.addPool tt.addPool
    su.addTarget (su.canonical 687 (by decide +kernel)) ua va uz vz
    (us.trans (sp.trans vs.symm)) (ud.trans (rbx.trans vd.symm))
  have decorate {s u x : Cpu} {p : G1 Fp} (fact : BoundaryInfinityFacts base .finish s u)
      (work : (childWorkspace (s.regs.get .rsp)).Valid)
      (post : FinalChildPost u x (base+687#64) p) : FinalChildPost s x (base+687#64) p := by
    have hs := fact.stable .rsp (by decide) (by decide) (by decide)
    have hd := fact.stable .rbx (by decide) (by decide) (by decide)
    refine ⟨post.pc,post.sp.trans hs,?_,post.live,hd ▸ post.output,?_⟩
    · intro i
      have ne : ∀ j : Fin 6, Crypto.X86_64.savedReg j ≠ .rax ∧ Crypto.X86_64.savedReg j ≠ .rcx ∧
          Crypto.X86_64.savedReg j ≠ .rdx := by decide +kernel
      exact (post.saved i).trans (fact.stable _ (ne i).1 (ne i).2.1 (ne i).2.2)
    · intro addr stack dest
      have inside := (workspace_regions_inside _ work).2.2.2.2.1
      have frame := @boundary_infinity_frame base .finish s u fact
        (workspace_regions_valid _ work).2.2.2.2.1 addr (fun hit => stack (inside addr hit))
      exact (post.frame addr (hs.symm ▸ stack) (hd.symm ▸ dest)).trans frame
  exact ⟨x,y,e++tail,pathS.append pathU,pathT.append pathV,
    decorate fs resS.work.valid xPost,decorate ft resT.work.valid yPost,by rw [List.length_append,lenHead,lenTail]⟩

#print axioms finish_pair
#print axioms finish_infinity_pair
end Crypto.BlsG1Mul.Standard.X86_64.ADX
