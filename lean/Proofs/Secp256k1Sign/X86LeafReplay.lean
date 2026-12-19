import Proofs.Secp256k1Sign.X86LeafEffect
import Proofs.Secp256k1PointAdd.X86Grants
import Proofs.P256PointLoad.X86Started

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.LocalReplay (Replay DataGrants observe fragment_replay)
open Crypto.Poly1305.X86_64 (DataPermitted CodeAuthority)
open Crypto.P256.PointLoad.X86_64 (Readable permits_read permits_write mul_inputs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open PointAdd.X86_64 (fieldImage fieldCode fieldRun fieldInputs field_checked leaf_accesses)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def leafEvents (j : Fin 9) (s : Cpu) := observe (fieldCode (fieldKind j)) s

private theorem lift_leaf_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.Ed25519.ScalarAdd.X86_64.DataGrants a ops s) : Crypto.X86_64.LocalReplay.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.Ed25519.ScalarAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (leaf_accesses s i kind).trans seen, allowed⟩, ih checked.2 tail⟩

variable {os sp pool base j b v} {s t : Cpu} {a : Authority}

theorem AtScalar.leaf_grants (pos : AtScalar os base sp pool j s)
    (h : LeafData (byteView s.mem) sp pool 920 j b v) (w : AuthorityWindow a sp 920)
    (rd : Readable a (orderRecord pool))
    (inputs : fieldInputs (fieldKind j) s) (live : (fieldRun (fieldKind j) s).ms = none) :
    DataGrants a (fieldCode (fieldKind j)) s := by
  have cell (c : Cell) := w.permit (scalar_cell w.toSpace c)
  have readLink : DataPermitted a ⟨false,s.regs.get .rsp,8⟩ := by
    rw [pos.stack]
    have fit := w.toSpace.stack 0 8 (by decide)
    rw [Space.link_slot] at fit
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      permits_read (w.permit fit).1 0 8 (by exact Nat.le_refl 8)
  have scratch := w.permit (w.toSpace.stack 8 48 (by decide))
  have scratchAddress : Crypto.HMACSHA256.X86_64.savedBase s = (substack sp 8 48).base := by
    rw [Crypto.HMACSHA256.X86_64.savedBase,pos.stack]
    rfl
  rcases field_kind j with add|mul
  · rw [add] at live ⊢
    have leaf : Crypto.Ed25519.ScalarAdd.X86_64.Windows a s := by
      constructor
      · rw [pos.output]; exact fun off fit => permits_write (cell _).2 off 8 fit
      · rw [pos.output]; exact fun off fit => permits_read (cell _).1 off 8 fit
      · rw [pos.lhs]; exact fun off fit => permits_read (cell _).1 off 8 fit
      · rw [pos.field_right h.right]; exact fun off fit => permits_read (cell _).1 off 8 fit
      · rw [pos.modulus]
        exact fun off fit => permits_read rd off 8 (by change off + 8 ≤ 104; omega)
      · intro off fit
        have zero : off = 0 := by omega
        subst off
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using readLink
    exact lift_leaf_grants (by decide +kernel)
      (Crypto.Ed25519.ScalarAdd.X86_64.data_grants leaf Crypto.Ed25519.ScalarAdd.X86_64.operands_checked live)
  · rw [mul] at inputs ⊢
    have rights : Crypto.P256.ModMul.X86_64.CallGrants a (reordered s) := by
      constructor
      · intro off width fit
        change DataPermitted a ⟨false,s.regs.get .rdi + BitVec.ofNat 64 off,width⟩
        rw [pos.lhs]; exact permits_read (cell _).1 _ _ fit
      · intro off width fit
        change DataPermitted a ⟨false,s.regs.get .rsi + BitVec.ofNat 64 off,width⟩
        rw [pos.field_right h.right]; exact permits_read (cell _).1 _ _ fit
      · intro off width fit
        change DataPermitted a ⟨false,s.regs.get .rdx + BitVec.ofNat 64 off,width⟩
        rw [pos.modulus]; exact permits_read rd _ _ (by change off + width ≤ 104; omega)
      · intro off width fit
        change DataPermitted a ⟨true,s.regs.get .rcx + BitVec.ofNat 64 off,width⟩
        rw [pos.output]; exact permits_write (cell _).2 _ _ fit
      · intro off fit
        change DataPermitted a ⟨false,Crypto.HMACSHA256.X86_64.savedBase s + BitVec.ofNat 64 off,8⟩
        rw [scratchAddress]; exact permits_read scratch.1 off 8 fit
      · intro off fit
        change DataPermitted a ⟨true,Crypto.HMACSHA256.X86_64.savedBase s + BitVec.ofNat 64 off,8⟩
        rw [scratchAddress]; exact permits_write scratch.2 off 8 fit
      · exact readLink
    exact Crypto.Ed25519.ScalarMul.X86_64.reorderedGrants s a pos.live
      (mul_inputs (reordered s) inputs.1 pos.live inputs.2.2 inputs.2.1) rights

structure LeafCode (os : SignImage.X86_64.System) (base : Val) (a : Authority) (j : Fin 9) (s : Cpu) : Prop where
  image : Crypto.X86_64.LocalReplay.loaded (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) s
  rights : CodeAuthority (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a
  data : DataGrants a (fieldCode (fieldKind j)) s
  inputs : fieldInputs (fieldKind j) s
  live : (fieldRun (fieldKind j) s).ms = none

theorem AtScalar.leaf_replay (pos : AtScalar os base sp pool j s) (code : LeafCode os base a j s) :
    Replay (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a s
      (fieldCode (fieldKind j)) (leafEvents j s) (fieldRun (fieldKind j) s) := by
  obtain ⟨_,path⟩ := Crypto.X86_64.LocalReplay.fragment_replay (field_checked (fieldKind j)) (by simpa using pos.pc)
    code.image code.rights code.data code.live
  rw [path.observes] at path
  exact path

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

private theorem common_trace {a b : Authority} {base : Val} {s t : Cpu} (kind : FieldOp)
    (entryA : s.rip = base) (entryB : t.rip = base)
    (imageA : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base s)
    (imageB : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base t)
    (codeA : CodeAuthority (fieldImage kind) base a) (codeB : CodeAuthority (fieldImage kind) base b)
    (grantsA : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode kind) s)
    (grantsB : Crypto.X86_64.LocalReplay.DataGrants b (fieldCode kind) t)
    (inputsA : fieldInputs kind s) (inputsB : fieldInputs kind t)
    (liveA : (runOps (fieldCode kind) s).ms = none)
    (liveB : (runOps (fieldCode kind) t).ms = none)
    (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    Crypto.X86_64.LocalReplay.observe (fieldCode kind) s = Crypto.X86_64.LocalReplay.observe (fieldCode kind) t := by
  have claim (kind : FieldOp) (nonmul : kind = .add ∨ kind = .sub)
      (imageA : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base s)
      (imageB : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base t)
      (codeA : CodeAuthority (fieldImage kind) base a) (codeB : CodeAuthority (fieldImage kind) base b)
      (grantsA : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode kind) s)
      (grantsB : Crypto.X86_64.LocalReplay.DataGrants b (fieldCode kind) t)
      (liveA : (runOps (fieldCode kind) s).ms = none)
      (liveB : (runOps (fieldCode kind) t).ms = none) :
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

theorem AtScalar.leaf_public {other} (p : AtScalar os base sp pool j s) (q : AtScalar os base sp pool j t)
    (l : LeafCode os base a j s) (r : LeafCode os base other j t) :
    leafEvents j s = leafEvents j t :=
  common_trace _ p.pc q.pc l.image r.image l.rights r.rights l.data r.data l.inputs r.inputs l.live r.live
    ⟨p.stack.trans q.stack.symm,p.output.trans q.output.symm,p.lhs.trans q.lhs.symm,
      p.rhs.trans q.rhs.symm,p.modulus.trans q.modulus.symm⟩

end Crypto.Secp256k1.Sign.X86_64
