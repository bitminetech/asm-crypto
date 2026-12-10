import Proofs.BlsG1Mul.X86ADXAmbientCall

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (pointRegion)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Mul.Standard.X86_64 (Workspace childWorkspace work_inside_owned saved_inside_owned capture_frame
  loaded_from_cells pool_words_from_cells pool_inverse_from_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem Call.serial {base : Val} (c : Call base) : SerialResources base c.clipped c.cpu := by
  let s := c.cpu
  let u := capturedState s
  have cap := capture_effect s c.live
  have rsp : u.regs.get .rsp = activeStack s := cap.stack
  have pt : u.regs.get .rbp = s.regs.get .rdi := cap.point
  have sc : scalarRegion u = scalarInput s := by unfold scalarRegion scalarInput; rw [show u.regs.get .r13 = _ from cap.scalar]
  have out : u.regs.get .rbx = s.regs.get .rdx := cap.out
  have pointRegionEq : pointRegion (u.regs.get .rbp) = pointInput s := by rw [pt]; rfl
  have outputRegionEq : pointRegion (u.regs.get .rbx) = pointOutput s := by rw [out]; rfl
  have frame (addr : Val) (away : ¬(callerOwned s).Contains addr) :
      (byteView u.mem).cells addr = (byteView s.mem).cells addr :=
    capture_frame s c.live c.savedValid addr (fun h => away (saved_inside_owned s c.callerValid addr h))
  have codeFrame (i : Image) (addr : Val) (hit : (imageRegion base i).Contains addr) :=
    frame addr (fun h => c.immutable addr (.inl ⟨i,hit⟩) (.inr h))
  have literalFrame (addr : Val) (hit : literalAt base addr) :=
    frame addr (fun h => c.immutable addr (.inr hit) (.inr h))
  have codeLoad (i : Image) :
      Crypto.X86_64.FieldReplay.loaded ((family base).bytes i) ((family base).address i) u :=
    loaded_from_cells (c.loaded i) (c.imageValid i) (codeFrame i)
  have codeExec (i : Image) (j : Nat) (h : j < Crypto.Keccak256.byteLength ((family base).bytes i)) :
      canonical ((family base).address i+BitVec.ofNat 64 j) = true ∧
        c.clipped.executable ((family base).address i+BitVec.ofNat 64 j) := by
    have g := c.codeAccess i j h
    exact ⟨g.1,g.2,⟨i,caller_region_contains_offset _ (c.imageValid i) j h⟩⟩
  have workIn (addr : Val) (hit : (childWorkspace (u.regs.get .rsp)).Contains addr) : (callerOwned s).Contains addr :=
    work_inside_owned s c.callerValid addr (rsp ▸ hit)
  have codeApart (i : Image) (addr : Val) (hit : (imageRegion base i).Contains addr) :
      ¬(childWorkspace (u.regs.get .rsp)).Contains addr :=
    fun h => c.immutable addr (.inl ⟨i,hit⟩) (.inr (workIn addr h))
  have poolApart (addr : Val) (hit : literalAt base addr) :
      ¬(childWorkspace (u.regs.get .rsp)).Contains addr :=
    fun h => c.immutable addr (.inr hit) (.inr (workIn addr h))
  have poolRead (addr : Val) (hit : literalAt base addr) : canonical addr = true ∧ c.clipped.readable addr :=
    let g := c.literalRead addr hit
    ⟨g.1,g.2,.inl (.inr (.inl hit))⟩
  have stackRead (addr : Val) (hit : (callerOwned s).Contains addr) : canonical addr = true ∧ c.clipped.readable addr :=
    let g := c.stackRead addr hit
    ⟨g.1,g.2,.inr (.inr hit)⟩
  have stackWrite (addr : Val) (hit : (callerOwned s).Contains addr) : canonical addr = true ∧ c.clipped.writable addr :=
    let g := c.stackWrite addr hit
    ⟨g.1,g.2,.inr hit⟩
  have work : Workspace c.clipped (u.regs.get .rsp) := by
    refine ⟨rsp.symm ▸ c.workValid,fun p h => stackRead p (workIn p h),
      fun p h => stackWrite p (workIn p h),?_⟩
    rw [rsp,activeStack,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,c.alignedSP]
    decide
  have dImg : DoubleChild.ImageResources base c.clipped u :=
    ⟨fun j => codeLoad (.double j),fun j => c.imageValid (.double j),fun j => codeExec (.double j),
      fun j => codeApart (.double j),c.doubleCallee,c.doubleResume⟩
  have aImg : AddChild.ImageResources base c.clipped u :=
    ⟨fun j => codeLoad (.add j),fun j => c.imageValid (.add j),fun j => codeExec (.add j),
      fun j => codeApart (.add j),c.addCallee,c.addResume,c.addDouble,c.addSelector,c.doubleReturn,c.selectorReturn⟩
  have dPool : DoubleChild.PoolResources base c.clipped u u := by
    refine ⟨c.doublePoolValid,fun op p h => poolApart p (.inl ⟨op,h⟩),
      fun op p h => poolRead p (.inl ⟨op,h⟩),?_,?_⟩
    · intro op
      exact (pool_words_from_cells (c.doublePoolValid op)
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))
        (fun p h => literalFrame p (.inl ⟨op,h⟩))).trans (c.doubleModulus op)
    · exact (pool_inverse_from_cells (c.doublePoolValid .mul) rfl
        (fun p h => literalFrame p (.inl ⟨.mul,h⟩))).trans c.doubleInverse
  have aPool : AddChild.PoolResources base c.clipped u u := by
    refine ⟨c.addPoolValid,fun op p h => poolApart p (.inr (.inl ⟨op,h⟩)),
      fun op p h => poolRead p (.inr (.inl ⟨op,h⟩)),?_,?_,c.oneValid,
      fun p h => poolApart p (.inr (.inr h)),fun p h => poolRead p (.inr (.inr h)),?_⟩
    · intro op
      exact (pool_words_from_cells (c.addPoolValid op)
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))
        (fun p h => literalFrame p (.inr (.inl ⟨op,h⟩)))).trans (c.addModulus op)
    · exact (pool_inverse_from_cells (c.addPoolValid .mul) rfl
        (fun p h => literalFrame p (.inr (.inl ⟨.mul,h⟩)))).trans c.addInverse
    · have same := pool_words_from_cells c.oneValid (by exact (by decide : 48 ≤ 48))
        (fun p h => literalFrame p (.inr (.inr h)))
      exact (congrArg Crypto.BlsFpNeg.Words.value same).trans c.one
  have rr : RoundResources base c.clipped u := by
    refine ⟨work,codeLoad .main,c.imageValid .main,c.codeRights,codeApart .main,dImg,aImg,dPool,aPool,
      c.doubleTarget,c.addTarget,pt.symm ▸ c.pointValid,?_,?_,sc.symm ▸ c.scalarValid,?_,?_⟩
    · intro p h; exact c.stackPoint p ⟨workIn p h.1,pointRegionEq ▸ h.2⟩
    · intro p h
      have g := c.readPoint p (pointRegionEq ▸ h)
      exact ⟨g.1,g.2,.inl (.inr (.inr (.inr (.inl (pointRegionEq ▸ h)))))⟩
    · intro p h; exact c.stackScalar p ⟨workIn p h.1,sc ▸ h.2⟩
    · intro p h
      have g := c.readScalar p (sc ▸ h)
      exact ⟨g.1,g.2,.inl (.inr (.inr (.inr (.inr (sc ▸ h)))))⟩
  have finalOutput : AddChild.FinalOutput base c.clipped u := by
    refine ⟨out.symm ▸ c.outputValid,out.symm ▸ c.alignedOutput,?_,?_,?_,?_,?_⟩
    · intro p h
      have g := c.writeOutput p (outputRegionEq ▸ h)
      exact ⟨g.1,g.2,.inl (outputRegionEq ▸ h)⟩
    · intro p h; exact c.stackOutput p ⟨workIn p h.2,outputRegionEq ▸ h.1⟩
    · intro i p h; exact c.immutable p (.inl ⟨.add i,h.2⟩) (.inl (outputRegionEq ▸ h.1))
    · intro op p h; exact c.immutable p (.inr (.inr (.inl ⟨op,h.2⟩))) (.inl (outputRegionEq ▸ h.1))
    · intro p h; exact c.immutable p (.inr (.inr (.inr h.2))) (.inl (outputRegionEq ▸ h.1))
  have savedWrite (p : Val) (hit : (entrySaved s).Contains p) :=
    stackWrite p (saved_inside_owned s c.callerValid p hit)
  refine ⟨⟨c.pc,c.live,c.loaded .main,c.codeRights,c.savedValid,savedWrite,rr⟩,
    c.callerValid,c.stackLinkValid,c.linkValid,c.outputLink,c.stackOutput,c.stackPoint,c.stackScalar,finalOutput,
    fun p h => c.immutable p (.inl ⟨.main,h.2⟩) (.inl h.1),c.target,?_⟩
  intro i hi
  by_cases save : i < 48
  · exact stackRead _ (saved_inside_owned s c.callerValid _
      (caller_region_contains_offset _ c.savedValid i save))
  · have eq : (entrySaved s).base+BitVec.ofNat 64 i = (entryLink s).base+BitVec.ofNat 64 (i-48) := by
      have e : i = 48 + (i-48) := by omega
      rw [show BitVec.ofNat 64 i = 48#64+BitVec.ofNat 64 (i-48) by conv_lhs => rw [e]; exact BitVec.ofNat_add ..]
      unfold entrySaved entryLink Crypto.HMACSHA256.X86_64.savedBase
      bv_omega
    rw [eq]
    have hit := caller_region_contains_offset _ c.linkValid (i-48) (by change i-48 < 8; omega)
    have g := c.readLink _ hit
    exact ⟨g.1,g.2,.inl (.inr (.inr (.inl hit)))⟩

#print axioms Call.serial
end Crypto.BlsG1Mul.Standard.X86_64.ADX
