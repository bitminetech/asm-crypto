import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointArgs


set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Access reg_put)
open Crypto.Keccak256 (CodeLoaded byteLength decodedBytes instructionAt)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations decodeChunk)
open Crypto.Poly1305.RISCV64 (execute CodeGrants executableAt)
open Crypto.ARM64.Imported (address_delta)
open Calls (locate bytes readCode fetchAt)

def check (p : Placement) : Nat → List Op → Bool
  | _, [] => true
  | off, i :: rest =>
    decide (locate p off = some i ∧ off < 2^64 ∧ off % 2 = 0 ∧ off + i.width ≤ byteLength (bytes p))
      && i.linear && check p (off + i.width) rest

def PureSteps : List Op → CPU → Prop
  | [], _ => True
  | i :: rest, s => i.accesses s = [.fetch s.pc i.width] ∧ (i.step s).mem = s.mem ∧
    PureSteps rest (i.step s)

inductive Path (p : Placement) (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Path p base s [] s
  | step {s t : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetchAt p base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : Path p base (op.step s) events t) : Path p base s (op.accesses s :: events) t

theorem Path.append {p : Placement} {base : Addr} {a b c : CPU} {xs ys : List (List Access)}
    (first : Path p base a xs b) (last : Path p base b ys c) : Path p base a (xs++ys) c := by
  induction first with
  | nil => exact last
  | step fetch grant _ ih => exact .step fetch grant (ih last)

theorem sequence {p : Placement} {base : Addr} {instructions : List Op} {start : Nat} {s : CPU}
    (ok : check p start instructions = true) (pc : s.pc = base + BitVec.ofNat 64 start)
    (code : CodeLoaded (readCode s) base (bytes p)) (entry : CodeGrants (bytes p) base s)
    (pureSteps : PureSteps instructions s) :
    Path p base s (observations instructions s) (runDecoded instructions s) := by
  induction instructions generalizing start s with
  | nil => exact .nil _
  | cons i rest ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨dec,fit,even,range⟩,linear⟩,next⟩ := ok
    obtain ⟨fetch,mem,remaining⟩ := pureSteps
    have rel : (s.pc - base).toNat = start := by
      rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    have fetched : fetchAt p base s = some i := by
      change (locate p (s.pc - base).toNat).bind
        (fun op => decodeChunk (Crypto.Keccak256.fetchBytes (readCode s) s.pc op.width)) = _
      rw [rel,dec,Option.bind_some,pc]
      unfold locate instructionAt at dec
      obtain ⟨sites,scanned,found⟩ := Option.bind_eq_some_iff.mp dec
      obtain ⟨pair,selected,exactOp⟩ := Option.bind_eq_some_iff.mp found
      have eq : pair = (start,i) := Prod.ext (by simpa using List.find?_some selected)
        (Option.some.inj exactOp)
      have present := List.mem_of_find?_eq_some selected
      rw [eq] at present
      obtain ⟨decoded⟩ := decodedBytes scanned present
      exact decoded.fetch_code code
    have advance := i.linear_pc linear s
    rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at advance
    have kept : readCode (i.step s) = readCode s := by funext x; unfold readCode; rw [mem]
    refine .step fetched ?_ (ih next advance (by rw [kept]; exact code)
      ⟨entry.align,by rw [mem]; exact entry.executable⟩ remaining)
    rw [fetch,List.all_cons,List.all_nil,Bool.and_true]
    exact executableAt entry start i.width pc even range

theorem checked (proof : Bool) {p : Placement} (placed : p ∈ riscvShaCalls) :
    check p (offset proof) ((ops proof).map Op.core) = true := by
  have all : riscvShaCalls.all (fun q => check q (offset proof) ((ops proof).map Op.core)) = true := by
    cases proof <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

def launch (proof : Bool) (p : Placement) (base : Addr) (s : CPU) :=
  Calls.entered p (call proof) base (execute (ops proof) s)

def log (proof : Bool) (s : CPU) :=
  Crypto.Poly1305.RISCV64.observations (ops proof) s ++ [[Access.fetch (execute (ops proof) s).pc 4]]

private theorem pure_ops (proof : Bool) (s : CPU) :
    PureSteps ((ops proof).map Op.core) s := by
  open Crypto.BlsXmd.RISCV64 Crypto.Poly1305.RISCV64 in
    cases proof <;> simp (config := {decide := true}) [PureSteps,ops,src,dst,li,ins,lift,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.width,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.width,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.width,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put]

private theorem events_core (xs : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (xs.map Op.core) s = Crypto.Poly1305.RISCV64.observations xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,observations,Op.accesses,Op.step,ih,
      Crypto.Poly1305.RISCV64.observations]

private theorem jump (proof : Bool) (p : Placement) (base : Addr) (u : CPU) :
    let t := Calls.entered p (call proof) base u
    t.pc = base - 4448#64 ∧ t.reg 1 = base + (if proof then 324#64 else 194#64) ∧
    t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 ∧ t.reg 2 = u.reg 2 ∧ t.mem = u.mem := by
  cases proof <;> simp (config := {decide := true}) [Calls.entered,call,offset,target,delta,link,
    BitVec.sub_eq_add_neg,CPU.reg,CPU.put]

theorem run (proof : Bool) {p : Placement} (base : Addr) (s : CPU)
    (placed : p ∈ riscvShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset proof))
    (code : CodeLoaded (readCode s) base (bytes p)) (entry : CodeGrants (bytes p) base s) :
    let t := launch proof p base s
    Path p base s (log proof s) t ∧
    t.pc = base - 4448#64 ∧ t.reg 1 = base + (if proof then 324#64 else 194#64) ∧
    t.reg 10 = s.reg 24 * 48#64 + s.reg (src proof) ∧
    t.reg 11 = s.reg 24 * 144#64 + s.reg (dst proof) ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  have front := sequence (checked proof placed) pc code entry (pure_ops proof s)
  rw [events_core,Crypto.AES128CTR.RISCV64.run_core] at front
  obtain ⟨inp,out,_,_,pos,sp,mem⟩ := effect proof s
  let u := execute (ops proof) s
  have atCall : u.pc = base + BitVec.ofNat 64 (call proof).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rfl
  have keep : readCode u = readCode s := by funext x; unfold readCode u; rw [mem]
  obtain ⟨fetch,grant,ev,step⟩ := Calls.call_replay u placed (linked proof).2 atCall
    (by rw [keep];exact code) ⟨entry.align,by unfold u;rw [mem];exact entry.executable⟩
  have last := Path.step fetch grant (.nil _)
  rw [step,ev] at last
  obtain ⟨dest,ret,a,b,stack,ram⟩ := jump proof p base u
  exact ⟨front.append last,dest,ret,a.trans inp,b.trans out,stack.trans sp,ram.trans mem⟩

#print axioms sequence
#print axioms checked
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs
