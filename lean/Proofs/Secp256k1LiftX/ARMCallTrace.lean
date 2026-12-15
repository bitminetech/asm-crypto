import Proofs.Secp256k1LiftX.ARMPublic

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.ARM64 (fieldCode fieldRun)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (fragment_replay)

private theorem leaf_public {base : BitVec 64} {v z : State} (op : FieldOp)
    (same : SameChild v z) (pc : v.pc = fieldBase base op)
    (loadedA : (imageAt base (.field op)).CodeLoaded v.mem)
    (loadedB : (imageAt base (.field op)).CodeLoaded z.mem)
    (liveA : (fieldRun op v).status = .Running) (liveB : (fieldRun op z).status = .Running) :
    fieldTrace op v = fieldTrace op z := by
  have initial : PublicRegisters [0,1,2,3,30] v z := by
    refine ⟨same.pc,same.stack,?_⟩
    intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    exacts [same.left,same.right,same.table,same.result,same.link]
  have a : v.pc = fieldBase base op + BitVec.ofNat 64 0 := by simpa using pc
  have b : z.pc = fieldBase base op + BitVec.ofNat 64 0 := same.pc.symm.trans a
  cases op with
  | mul =>
    obtain ⟨_,p⟩ := fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 a loadedA liveA
    obtain ⟨_,q⟩ := fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 b loadedB liveB
    exact p.decoded_events.symm.trans ((Crypto.Ed25519.ScalarMul.ARM64.publicTrace p q initial).trans q.decoded_events)
  | add =>
    obtain ⟨_,p⟩ := fragment_replay Crypto.Ed25519.ScalarAdd.ARM64.verified_code.2.1 a loadedA liveA
    obtain ⟨_,q⟩ := fragment_replay Crypto.Ed25519.ScalarAdd.ARM64.verified_code.2.1 b loadedB liveB
    exact p.decoded_events.symm.trans ((Crypto.Ed25519.ScalarAdd.ARM64.public_trace p q initial).trans q.decoded_events)
  | sub =>
    obtain ⟨_,p⟩ := fragment_replay Crypto.Secp256k1.ModSub.ARM64.verified_code.2.1 a loadedA liveA
    obtain ⟨_,q⟩ := fragment_replay Crypto.Secp256k1.ModSub.ARM64.verified_code.2.1 b loadedB liveB
    exact p.decoded_events.symm.trans ((Crypto.Secp256k1.ModSub.ARM64.public_trace p q initial).trans q.decoded_events)

theorem CallEvents.public_trace {base : BitVec 64} {s t : State} {i p q}
    (first : Invocation base s) (second : Invocation base t) (same : work s = work t)
    (left : CallEvents base s i p) (right : CallEvents base t i q) : p = q := by
  obtain ⟨u,v,_,_,e,site,entry,path,body,rfl⟩ := left
  obtain ⟨w,z,_,_,f,site',entry',path',body',rfl⟩ := right
  obtain ⟨here,child⟩ := same_site same e.regs f.regs site site' entry entry'
  refine congrArg₂ List.append (here.entry i) ?_
  cases body with
  | power c index ca ea =>
    subst i
    cases body' with
    | power d _ cb eb => exact child.power c d ca cb ea eb
    | field _ bad => cases bad
  | field op kind live =>
    cases body' with
    | power _ index => subst i; cases kind
    | field other kind' active =>
      have eq := Operation.field.inj (kind.symm.trans kind')
      subst other
      exact leaf_public op child (entry.pc.trans (target_field base i op kind))
        (path.keeps_code (first.loaded (.field op))) (path'.keeps_code (second.loaded (.field op))) live active

theorem CallList.public_trace {base : BitVec 64} {s t : State} {indices p q}
    (first : Invocation base s) (second : Invocation base t) (same : work s = work t)
    (left : CallList base s indices p) (right : CallList base t indices q) : p = q := by
  induction left generalizing q with
  | nil => cases right; rfl
  | cons head rest ih =>
    cases right with
    | cons firstEvent later =>
      exact congrArg₂ List.append (CallEvents.public_trace first second same head firstEvent) (ih later)

end Crypto.Secp256k1.LiftX.ARM64
