import Proofs.Secp256k1LiftX.X86Public

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldCode fieldRun fieldInputs fieldImage leaf_accesses)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Event)
private theorem add_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.X86_64.LocalReplay.DataGrants a ops s) : Crypto.Ed25519.ScalarAdd.X86_64.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.Ed25519.ScalarAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (leaf_accesses s i kind).symm.trans seen, allowed⟩, ih checked.2 tail⟩

private theorem add_trace {bytes : List (Array UInt8)} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Crypto.Ed25519.ScalarAdd.X86_64.Replay bytes base a s ops events t) :
    events = Crypto.X86_64.LocalReplay.observe ops s := by
  induction path with
  | nil => rfl
  | @step s t i rest events data live fetched kind seen grants tail ih =>
    have observed := (leaf_accesses s i kind).trans seen
    simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, observed, Option.getD_some, ← ih]


private theorem child_public_leaf {s t : Cpu} (pc : s.rip = t.rip)
    (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    Crypto.AES128CTR.X86_64.PublicRegisters Crypto.Ed25519.ScalarAdd.X86_64.addressRegisters s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [Crypto.Ed25519.ScalarAdd.X86_64.addressRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  exacts [same.result, same.left, same.right, same.table, same.stack]

private theorem leaf_public {a b : Authority} {base : Val} {s t : Cpu} (kind : FieldOp)
    (entryA : s.rip = base) (entryB : t.rip = base)
    (imageA : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base s)
    (imageB : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base t)
    (codeA : CodeAuthority (fieldImage kind) base a) (codeB : CodeAuthority (fieldImage kind) base b)
    (grantsA : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode kind) s)
    (grantsB : Crypto.X86_64.LocalReplay.DataGrants b (fieldCode kind) t)
    (inputsA : fieldInputs kind s) (inputsB : fieldInputs kind t)
    (liveA : (execute (fieldCode kind) s).ms = none)
    (liveB : (execute (fieldCode kind) t).ms = none)
    (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    Crypto.X86_64.LocalReplay.observe (fieldCode kind) s = Crypto.X86_64.LocalReplay.observe (fieldCode kind) t := by
  have claim (kind : FieldOp) (nonmul : kind = .add ∨ kind = .sub)
      (imageA : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base s)
      (imageB : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base t)
      (codeA : CodeAuthority (fieldImage kind) base a) (codeB : CodeAuthority (fieldImage kind) base b)
      (grantsA : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode kind) s)
      (grantsB : Crypto.X86_64.LocalReplay.DataGrants b (fieldCode kind) t)
      (liveA : (execute (fieldCode kind) s).ms = none)
      (liveB : (execute (fieldCode kind) t).ms = none) :
      Crypto.X86_64.LocalReplay.observe (fieldCode kind) s = Crypto.X86_64.LocalReplay.observe (fieldCode kind) t := by
    have checked : Crypto.Ed25519.ScalarAdd.X86_64.checkFragment (fieldImage kind) 0 (fieldCode kind) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have safe : (fieldCode kind).all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have path : Crypto.Ed25519.ScalarAdd.X86_64.checkedPath (fieldCode kind) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    obtain ⟨eventsA, traceA⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay checked (by simpa using entryA)
      imageA codeA (add_grants safe grantsA) liveA
    obtain ⟨eventsB, traceB⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay checked (by simpa using entryB)
      imageB codeB (add_grants safe grantsB) liveB
    exact (add_trace traceA).symm.trans ((traceA.public_trace traceB path
      (child_public_leaf (entryA.trans entryB.symm) same)).trans (add_trace traceB))
  cases kind
  · have aLive : s.ms = none := Crypto.Poly1305.X86_64.execute_live_before _ _ liveA
    have bLive : t.ms = none := Crypto.Poly1305.X86_64.execute_live_before _ _ liveB
    have aValues := Crypto.P256.PointLoad.X86_64.mul_inputs (reordered s) inputsA.1 aLive inputsA.2.2 inputsA.2.1
    have bValues := Crypto.P256.PointLoad.X86_64.mul_inputs (reordered t) inputsB.1 bLive inputsB.2.2 inputsB.2.1
    exact Crypto.Ed25519.ScalarMul.X86_64.reorderedPublic s t (entryA.trans entryB.symm) aLive bLive aValues bValues same
  · exact claim .add (.inl rfl) imageA imageB codeA codeB grantsA grantsB liveA liveB
  · exact claim .sub (.inr rfl) imageA imageB codeA codeB grantsA grantsB liveA liveB


theorem CallEvents.public_trace {base : BitVec 64} {a b : Authority} {s t : Cpu} {i p q}
    (first : Invocation base a s) (second : Invocation base b t) (same : work s = work t)
    (left : CallEvents base a s i p) (right : CallEvents base b t i q) : p = q := by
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
      have x := e.regs.addresses i site entry
      have y := f.regs.addresses i site' entry'
      have h := first.field_inputs e entry x op
      have k := second.field_inputs f entry' y op
      have access := first.access (.field op)
      have access' := second.access (.field op)
      exact leaf_public op (entry.pc.trans (target_field base i op kind))
        (entry'.pc.trans (target_field base i op kind))
        (path.keeps_code access (first.code (.field op))) (path'.keeps_code access' (second.code (.field op)))
        ⟨access.code,access.separate⟩ ⟨access'.code,access'.separate⟩
        (first.field_grants e.regs entry x op h live) (second.field_grants f.regs entry' y op k active)
        h k live active ⟨child.stack,child.result,child.left,child.right,child.table⟩

theorem CallList.public_trace {base : BitVec 64} {a b : Authority} {s t : Cpu} {indices p q}
    (first : Invocation base a s) (second : Invocation base b t) (same : work s = work t)
    (left : CallList base a s indices p) (right : CallList base b t indices q) : p = q := by
  induction left generalizing q with
  | nil => cases right; rfl
  | cons head rest ih =>
    cases right with
    | cons firstEvent later =>
      exact congrArg₂ List.append (CallEvents.public_trace first second same head firstEvent) (ih later)

end Crypto.Secp256k1.LiftX.X86_64
