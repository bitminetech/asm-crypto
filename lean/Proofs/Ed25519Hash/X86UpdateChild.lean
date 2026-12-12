import Proofs.Ed25519Hash.X86ChildEdges

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.SHA512Blocks.X86_64.Caller (AuthorityFlows)
open Crypto.SHA512Update.X86_64 (CallerGrants PublicEntry MatchedUpdateResult updateScope scopedAuthority)
open Crypto.SHA512Block.X86_64 (updateCountWord updateOffsetWord updateLengthWord)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Reference.SHA512Update (updateByteList)

structure UpdateReturned (profile : LinkProfile) (base : Val) (rights : Authority)
    (s stage : Cpu) (site : HashCall) (message : ByteList)
    (fit : (readInput (byteView (site.entry profile stage).mem)
      ((site.entry profile stage).regs.get .rdi)).count.toNat + message.bytes.size < 2^64)
    (events : List Event) (out : Cpu) : Prop where
  trace : Replay profile base rights stage events out
  pc : out.rip = base + BitVec.ofNat 64 (site.offset + 5)
  stack : out.regs.get .rsp = stage.regs.get .rsp
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = stage.regs.get (savedReg i)
  state : StateMatches (byteView out.mem) (stage.regs.get .rsp)
    (updateByteList (readInput (byteView (site.entry profile stage).mem)
      ((site.entry profile stage).regs.get .rdi)) message fit).2
  frame : ∀ p, ¬ (regionSlice (openingFrame s) 0 768).Contains p →
    ¬ (regionSlice (openingFrame s) 768 8).Contains p →
    ¬ (regionSlice (openingFrame s) 776 200).Contains p →
    out.mem.read p = stage.mem.read p

private theorem scopedFlows (base : Val) (s : Cpu) (extent : Nat) (auth : Authority) :
    AuthorityFlows (scopedAuthority base s extent auth) auth :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

private theorem closeUpdate {profile base rights s stage site desc extent message fit callEvents updateEvents out}
    (ready : CallSiteReady profile base rights s stage site)
    (placed : UpdateSite s stage site desc)
    (call : Called profile base site stage (site.entry profile stage))
    (edge : Replay profile base rights stage callEvents (site.entry profile stage))
    (body : Crypto.SHA512Update.X86_64.UpdateReplay (shaBase profile base)
      (scopedAuthority (updateBase profile base) (site.entry profile stage) extent rights)
      (site.entry profile stage) updateEvents out)
    (r : MatchedUpdateResult (updateBase profile base) (site.entry profile stage) message extent fit out) :
    UpdateReturned profile base rights s stage site message fit (callEvents ++ updateEvents) out := by
  have geo := placed.geometry (extent := extent) ready.edge call
  have effect := site.child_effect stage ready.live ready.edge
  obtain ⟨_, abi⟩ := r.abi
  refine ⟨edge.append (Replay.fromSHA body.linked (scopedFlows _ _ _ _)),
    abi.pc.trans call.returnWord, ?_, abi.live, ?_, ?_, ?_⟩
  · rw [abi.stack, call.stack, BitVec.sub_add_cancel]
  · intro i
    refine (abi.saved i).trans (effect.2.2.2 _ ?_ ?_ ?_)
    all_goals revert i; decide +kernel
  · exact effect.2.1 ▸ r.state
  · intro p noFrame noLink noCtx
    refine (r.frame p ?_).trans (ready.outside p noLink)
    change ¬ ((Crypto.SHA512Update.X86_64.contextRegion (site.entry profile stage)).Contains p ∨
      (Crypto.SHA512Update.X86_64.frameRegion (site.entry profile stage)).Contains p)
    rw [geo.context, geo.frame]
    exact fun hit => hit.elim noCtx noFrame

set_option maxHeartbeats 1200000 in
theorem updateChild_matched {profile base a b s t stageS stageT site descS descT m n ex ey}
    (readyS : CallSiteReady profile base a s stageS site)
    (readyT : CallSiteReady profile base b t stageT site)
    (siteS : UpdateSite s stageS site descS) (siteT : UpdateSite t stageT site descT)
    (dataS : UpdateData profile base a s (site.entry profile stageS) descS m ex)
    (dataT : UpdateData profile base b t (site.entry profile stageT) descT n ey)
    (codeS : UpdateCode profile base a (site.entry profile stageS))
    (codeT : UpdateCode profile base b (site.entry profile stageT))
    (publicSP : stageS.regs.get .rsp = stageT.regs.get .rsp)
    (publicDesc : descS = descT)
    (publicOffset : m.offset = n.offset)
    (publicLength : m.bytes.size = n.bytes.size)
    (publicCount : (readInput (byteView (site.entry profile stageS).mem)
      ((site.entry profile stageS).regs.get .rdi)).count =
      (readInput (byteView (site.entry profile stageT).mem) ((site.entry profile stageT).regs.get .rdi)).count)
    (fitS : (readInput (byteView (site.entry profile stageS).mem)
      ((site.entry profile stageS).regs.get .rdi)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput (byteView (site.entry profile stageT).mem)
      ((site.entry profile stageT).regs.get .rdi)).count.toNat + n.bytes.size < 2^64) :
    ∃ events outS outT, UpdateReturned profile base a s stageS site m fitS events outS ∧
      UpdateReturned profile base b t stageT site n fitT events outT ∧
      events.length ≤ 13000 * m.bytes.size + 15003 := by
  obtain ⟨enter, enterS, enterT, calledS, calledT, enterCost⟩ := site.handoff_matched stageS stageT
    readyS.setup readyT.setup readyS.edge readyT.edge
    publicSP (readyS.pc.trans readyT.pc.symm) readyS.live readyT.live
  have sx := (siteS.admit readyS.edge calledS dataS codeS readyS.returnCanonical).scoped
  have ty := (siteT.admit readyT.edge calledT dataT codeT readyT.returnCanonical).scoped
  have effectS := site.child_effect stageS readyS.live readyS.edge
  have effectT := site.child_effect stageT readyT.live readyT.edge
  have pub : PublicEntry (site.entry profile stageS) (site.entry profile stageT) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, calledS.returnWord.trans calledT.returnWord.symm⟩
    · rw [calledS.stack, calledT.stack, publicSP]
    · rw [effectS.2.1, effectT.2.1, publicSP]
    · rw [effectS.2.2.1, effectT.2.2.1, siteS.descriptor, siteT.descriptor, publicDesc]
    · rw [sx.offsetWord, ty.offsetWord, publicOffset]
    · rw [sx.lengthWord, ty.lengthWord, publicLength]
    · unfold updateCountWord
      rw [byteView_read64, byteView_read64]
      exact congrArg (· &&& 127#64) publicCount
  obtain ⟨events, outS, outT, bodyS, bodyT, rS, rT, cost⟩ := sx.matched_result ty pub fitS fitT
  have limit : site.arguments.length ≤ 2 := by cases site <;> decide +kernel
  exact ⟨enter ++ events, outS, outT, closeUpdate readyS siteS calledS enterS bodyS rS,
    closeUpdate readyT siteT calledT enterT bodyT rT, by simp only [List.length_append]; omega⟩

end Crypto.Ed25519.Hash.X86_64
