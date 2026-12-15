import Proofs.Secp256k1LiftX.RISCVPublic

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldCode fieldRun)

private theorem observed (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.observations (ops.map extended) s =
    Crypto.AES128CTR.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

private theorem leaf_public {v z : CPU} (op : FieldOp) (same : SameChild v z) :
    fieldTrace op v = fieldTrace op z := by
  rw [fieldTrace,fieldTrace,observed,observed]
  exact Crypto.Secp256k1.PointAdd.RISCV64.field_public op
    ⟨same.pc,same.left,same.right,same.table,same.result,same.link,same.stack⟩

theorem CallEvents.public_trace {base : BitVec 64} {s t : CPU} {i p q}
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
      exact leaf_public op child

theorem CallList.public_trace {base : BitVec 64} {s t : CPU} {indices p q}
    (first : Invocation base s) (second : Invocation base t) (same : work s = work t)
    (left : CallList base s indices p) (right : CallList base t indices q) : p = q := by
  induction left generalizing q with
  | nil => cases right; rfl
  | cons head rest ih =>
    cases right with
    | cons firstEvent later =>
      exact congrArg₂ List.append (CallEvents.public_trace first second same head firstEvent) (ih later)

end Crypto.Secp256k1.LiftX.RISCV64
