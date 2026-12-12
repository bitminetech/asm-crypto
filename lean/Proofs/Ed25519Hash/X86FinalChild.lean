import Proofs.Ed25519Hash.X86FinalAdmission

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.SHA512Final.X86_64 (PublicEntry final_bytes restore_final done)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

private def outerRoutine : Crypto.SHA512Final.X86_64.Routine → Crypto.SHA512Blocks.X86_64.Caller.Routine
  | .final => .final
  | .blocks => .blocks

private theorem childFetch {profile base} (r : Crypto.SHA512Final.X86_64.Routine) (s : Cpu) :
    Crypto.SHA512Final.X86_64.routineFetch (finalBase profile base) r s =
      Crypto.SHA512Blocks.X86_64.Caller.routineFetch (shaBase profile base) (outerRoutine r) s := by
  cases r
  · simp only [Crypto.SHA512Final.X86_64.routineFetch, Crypto.SHA512Final.X86_64.Routine.address,
      Crypto.SHA512Blocks.X86_64.Caller.routineFetch, Crypto.SHA512Blocks.X86_64.Caller.Routine.address,
      Crypto.SHA512Final.X86_64.Routine.offset, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Final.X86_64.Routine.image, Crypto.SHA512Blocks.X86_64.Caller.Routine.image, outerRoutine,
      BitVec.add_zero]
  · simp only [Crypto.SHA512Final.X86_64.routineFetch, Crypto.SHA512Final.X86_64.Routine.address,
      Crypto.SHA512Blocks.X86_64.Caller.routineFetch, Crypto.SHA512Blocks.X86_64.Caller.Routine.address,
      Crypto.SHA512Final.X86_64.Routine.offset, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Final.X86_64.Routine.image, Crypto.SHA512Blocks.X86_64.Caller.Routine.image, outerRoutine]
    rw [BitVec.add_assoc]
    rfl

private theorem rebaseFinal {profile base authority s events out}
    (path : Crypto.SHA512Final.X86_64.LinkedReplay (finalBase profile base) authority s events out) :
    Crypto.SHA512Blocks.X86_64.Caller.LinkedReplay (shaBase profile base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step r fetched form grants _ ih => exact .step (outerRoutine r) ((childFetch r _).symm.trans fetched) form grants ih

private theorem linkedFinal {profile base rights child events out}
    (path : Crypto.SHA512Final.X86_64.LinkedReplay (finalBase profile base)
      (finalRights (finalBase profile base) child rights) child events out) :
    Replay profile base rights child events out :=
  Replay.fromSHA (rebaseFinal path) (finalFlows _ _ _)

structure FinalReturned (profile : LinkProfile) (base : Val) (rights : Authority)
    (s stage : Cpu) (value : Input) (events : List Event) (out : Cpu) : Prop where
  trace : Replay profile base rights stage events out
  stack : out.regs.get .rsp = s.regs.get .rsp - 328#64
  pc : out.rip = base + 117#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  unspilled : ∀ i : Fin 6, 2 ≤ i.val → out.regs.get (savedReg i) = s.regs.get (savedReg i)
  saved : ∀ p, (savedExtent s).Contains p → out.mem.read p = (savedMemory s).read p
  frame : ∀ p, ¬(openingFrame s).Contains p → ¬(outputRegion s).Contains p → out.mem.read p = s.mem.read p
  digest : ∀ i : Fin 64, out.mem.read (s.regs.get .rcx + BitVec.ofNat 64 i.val) =
    (digestState value).bytes[i.val].toBitVec

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
private theorem closeFinal {profile base rights s stage value words enters runs}
    (c : StreamingMemory profile base rights s words) (m : FinalMemory profile base rights s)
    (h : StreamStage profile base s .final stage value)
    (called : Called profile base .final stage (HashCall.final.entry profile stage))
    (handoff : Replay profile base rights stage enters (HashCall.final.entry profile stage))
    (body : Crypto.SHA512Final.X86_64.LinkedReplay (finalBase profile base)
      (finalRights (finalBase profile base) (HashCall.final.entry profile stage) rights)
      (HashCall.final.entry profile stage) runs (done (HashCall.final.entry profile stage) value)) :
    FinalReturned profile base rights s stage value (enters ++ runs) (done (HashCall.final.entry profile stage) value) := by
  let child := HashCall.final.entry profile stage
  let ready := finalReady c m h
  have geo := final_geometry h ready called
  have entry := (finalAdmission c m h called).1
  have abi := restore_final entry
  have args := HashCall.final.child_effect stage ready.live ready.edge
  have immutable (p : Val) (ctx : ¬(regionSlice (openingFrame s) 776 200).Contains p)
      (stk : ¬(regionSlice (openingFrame s) 8 760).Contains p)
      (link : ¬(regionSlice (openingFrame s) 768 8).Contains p) (out : ¬(outputRegion s).Contains p) :
      (done child value).mem.read p = stage.mem.read p := by
    refine (body.keepsReadOnly p ?_).trans (ready.outside p link)
    intro writes
    rcases writes.2 with hit | hit | hit
    · exact ctx (geo.ctx ▸ hit)
    · exact out (geo.digest ▸ hit)
    · exact stk (geo.stack ▸ hit)
  refine ⟨handoff.append (linkedFinal body), ?_, abi.pc.trans called.returnWord,
    abi.live, abi.status, ?_, ?_, ?_, ?_⟩
  · exact abi.stack.trans ((congrArg (· + 8#64) called.stack).trans ((BitVec.sub_add_cancel _ _).trans h.stack))
  · intro i untouched
    refine (abi.saved i).trans ((args.2.2.2 _ ?_ ?_ ?_).trans (h.unspilled i untouched))
    all_goals clear untouched; revert i; decide +kernel
  · intro p saved
    have apart (o n : Nat) (ordered : o + n ≤ 1088) :
        ¬(regionSlice (openingFrame s) o n).Contains p := fun hit =>
      regionSlices_disjoint _ o n 1088 16 ready.frame ordered (by decide : 1088 + 16 ≤ 1104) p ⟨hit, saved⟩
    exact (immutable p (apart 776 200 (by decide)) (apart 8 760 (by decide)) (apart 768 8 (by decide))
      (fun hit => m.outputFrame p ⟨hit,
        regionSlice_inside _ 1088 16 ready.frame (by decide : 1088 + 16 ≤ 1104) p saved⟩)).trans (h.saved p saved)
  · intro p outside out
    have miss (o n : Nat) (fits : o + n ≤ 1104) : ¬(regionSlice (openingFrame s) o n).Contains p :=
      fun hit => outside (regionSlice_inside _ o n ready.frame fits p hit)
    exact (immutable p (miss 776 200 (by decide)) (miss 8 760 (by decide)) (miss 768 8 (by decide)) out).trans (h.outside p outside)
  · intro i
    have originalInput := h.childInput ready
    have chain := originalInput ▸ finalChain child
    have tail := originalInput ▸ finalTail child
    have output : child.regs.get .rsi = s.regs.get .rcx := args.2.2.1.trans h.outputPtr
    rw [← output]
    exact final_bytes entry chain tail i

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem finalChild_matched {profile base a b s t stageS stageT x y words}
    (left : StreamingMemory profile base a s words) (right : StreamingMemory profile base b t words)
    (ma : FinalMemory profile base a s) (mb : FinalMemory profile base b t)
    (ha : StreamStage profile base s .final stageS x) (hb : StreamStage profile base t .final stageT y)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (out : s.regs.get .rcx = t.regs.get .rcx)
    (count : x.count = y.count) :
    ∃ ev endS endT, FinalReturned profile base a s stageS x ev endS ∧
      FinalReturned profile base b t stageT y ev endT ∧ ev.length ≤ 22503 := by
  have la := finalReady left ma ha
  have lb := finalReady right mb hb
  have spStage := ha.stack.trans ((congrArg (· - 328#64) sp).trans hb.stack.symm)
  obtain ⟨front, frontS, frontT, calledS, calledT, cost⟩ :=
    HashCall.final.handoff_matched stageS stageT la.setup lb.setup la.edge lb.edge spStage
      (la.pc.trans lb.pc.symm) la.live lb.live
  obtain ⟨inputS, blocksS⟩ := finalAdmission left ma ha calledS
  obtain ⟨inputT, blocksT⟩ := finalAdmission right mb hb calledT
  have argS := HashCall.final.child_effect stageS la.live la.edge
  have argT := HashCall.final.child_effect stageT lb.live lb.edge
  have same : PublicEntry (HashCall.final.entry profile stageS) (HashCall.final.entry profile stageT) x y :=
    ⟨count, argS.2.1.trans (spStage.trans argT.2.1.symm),
      (argS.2.2.1.trans ha.outputPtr).trans (out.trans (argT.2.2.1.trans hb.outputPtr).symm),
      calledS.stack.trans ((congrArg (· - 8#64) spStage).trans calledT.stack.symm),
      calledS.returnWord.trans calledT.returnWord.symm⟩
  obtain ⟨body, runS, runT, bodyCost⟩ := Crypto.SHA512Final.X86_64.paired inputS inputT blocksS blocksT same
  refine ⟨front ++ body, _, _, closeFinal left ma ha calledS frontS runS,
    closeFinal right mb hb calledT frontT runT, ?_⟩
  change front.length = 3 at cost
  simp only [List.length_append]
  omega

end Crypto.Ed25519.Hash.X86_64
