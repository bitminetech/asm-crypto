import Proofs.BlsG2Add.ARMCall
import Proofs.BlsG2Add.ARMPredicateTrace
import Proofs.BlsG2Add.ARMFrameTrace
import Proofs.BlsG2Add.ARMStageTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)
open Crypto.BlsG1AddAffine.ARM64 (local_events publicCode)
open Crypto.BlsG2Double.ARM64 (observed transcript_public)

private theorem wrapper_public {base : Word} {a b s t : State} {offset : Nat}
    (same : layout a = layout b)
    (here : AtWrapper base a s offset) (there : AtWrapper base b t offset) :
    PublicRegisters [19,20,21] s t := by
  refine ⟨here.pc.trans there.pc.symm,here.pointers.work.trans ((congrArg Layout.work same).trans there.pointers.work.symm),?_⟩
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact here.pointers.first.trans ((congrArg Layout.first same).trans there.pointers.first.symm)
  · exact here.pointers.second.trans ((congrArg Layout.second same).trans there.pointers.second.symm)
  · exact here.pointers.dst.trans ((congrArg Layout.destination same).trans there.pointers.dst.symm)

private theorem wrapper_flags_compare : needsFlags compareCode = false := by decide +kernel
private theorem wrapper_flags_double : needsFlags doubleArguments = false := by decide +kernel
private theorem wrapper_flags_identity : needsFlags identityCode = false := by decide +kernel
private theorem wrapper_flags_fill : needsFlags selectArgs = false := by decide +kernel

private theorem compare_public_checked : predicateCode [19,20,21] compareCode = true := by decide +kernel
private theorem double_public_checked : publicCode [19,20,21] doubleArguments = true := by decide +kernel
private theorem identity_public_checked : predicateCode [19,20,21] identityCode = true := by decide +kernel
private theorem fill_public_checked : publicCode [19,20,21] selectArgs = true := by decide +kernel

private theorem core_events {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {left right : List InstructionObservation}
    (rootS : CoreRoute a s left) (rootT : CoreRoute b t right) :
    left = right ∧ AtWrapper base a.cpu s 816 ∧ AtWrapper base b.cpu t 816 := by
  obtain ⟨p,finalS,headS,projectS,compareS,genericS,capS,prS,atS,cpS,gnS,endS,rfl,rfl⟩ := rootS.path
  obtain ⟨q,finalT,headT,projectT,compareT,genericT,capT,prT,atT,cpT,gnT,endT,rfl,rfl⟩ := rootT.path
  have cmp := predicate_events cpS cpT (wrapper_public same.layout atS atT)
    (fun h => by rw [wrapper_flags_compare] at h; cases h) compare_public_checked
  exact ⟨by rw [capture_events a b same capS capT,plan_events same.layout prS prT,
    cmp,plan_events same.layout gnS gnT],endS,endT⟩

private theorem selected_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {left right : List InstructionObservation}
    (atS : AtWrapper base a.cpu s 1004) (atT : AtWrapper base b.cpu t 1004)
    (p : EmissionRoute a s (atSelect s) (selectedStates (atSelect s) 36) left)
    (q : EmissionRoute b t (atSelect t) (selectedStates (atSelect t) 36) right) : left = right := by
  obtain ⟨headS,tailS,fillS,walkS,rfl⟩ := p.parts
  obtain ⟨headT,tailT,fillT,walkT,rfl⟩ := q.parts
  have prepared := local_events fillS fillT (wrapper_public same.layout atS atT)
    (fun h => by rw [wrapper_flags_fill] at h; cases h) fill_public_checked
  have sShape := p.prepared
  have tShape := q.prepared
  have addresses := wrapper_public same.layout sShape.ready tShape.ready
  have known : PublicRegisters [13,19,20,21,26,27] (atSelect s) (atSelect t) := by
    refine ⟨addresses.pc,addresses.stack,?_⟩
    intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sShape.index.trans tShape.index.symm
    · exact addresses.values _ (by decide)
    · exact addresses.values _ (by decide)
    · exact addresses.values _ (by decide)
    · exact sShape.infinityPointer.trans ((congrArg infinityBase same.layout).trans tShape.infinityPointer.symm)
    · exact sShape.genericPointer.trans ((congrArg genericBase same.layout).trans tShape.genericPointer.symm)
  rw [prepared.1,selection_public (fill_ready a sShape) (fill_ready b tShape) (by decide) known walkS walkT]

theorem call_events {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {left right : List InstructionObservation}
    (walkS : CallRoute a s left) (walkT : CallRoute b t right) : left = right := by
  obtain ⟨u,d1,_,enterS,coreS,preS,dblS,identS,selectS,endS,
    coreRouteS,argsS,childS,endedS,tagS,idsS,emittingS,returnReadyS,retS,rfl⟩ := walkS.phases
  obtain ⟨v,d2,_,enterT,coreT,preT,dblT,identT,selectT,endT,
    coreRouteT,argsT,childT,endedT,tagT,idsT,emittingT,returnReadyT,retT,rfl⟩ := walkT.phases
  obtain ⟨core,locS,locT⟩ := core_events a b same coreRouteS coreRouteT
  have args := local_events argsS argsT (wrapper_public same.layout locS locT)
    (fun h => by rw [wrapper_flags_double] at h; cases h) double_public_checked
  have branch : instructionObservation doubleCall (beforeDouble u) = instructionObservation doubleCall (beforeDouble v) :=
    call_observation_public _ args.2.1 args.2.2
  have doubleSame : BlsG2Double.ARM64.SamePublic (doubleInvocation a enterS).cpu (doubleInvocation b enterT).cpu := by
    constructor
    · exact enterS.src.trans ((congrArg Layout.first same.layout).trans enterT.src.symm)
    · exact enterS.dst.trans ((congrArg Layout.work same.layout).trans enterT.dst.symm)
    · exact enterS.pointers.work.trans ((congrArg Layout.work same.layout).trans enterT.pointers.work.symm)
    · exact enterS.lr.trans enterT.lr.symm
  have child := transcript_public _ _ doubleSame childS childT
  have identities := predicate_events idsS idsT (wrapper_public same.layout endedS.ready endedT.ready)
    (fun h => by rw [wrapper_flags_identity] at h; cases h) identity_public_checked
  have selection := selected_public a b same tagS tagT emittingS emittingT
  have last : endS = endT := by
    rw [observed retS,observed retT,return_events a returnReadyS,return_events b returnReadyT,
      same.layout,same.link,same.stack]
  rw [core,args.1,branch,child,identities,selection,last]

end Crypto.BlsG2Add.ARM64
