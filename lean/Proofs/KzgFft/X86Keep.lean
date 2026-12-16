import Proofs.KzgFft.X86FieldPair
set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


variable {c : Context} {s t : Cpu} {es : List (Event)}
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul.X86_64 (correctionConstants constantWord)
variable {authority : Authority}
theorem preserveCode {bytes : List (Array UInt8)} {ptr : Address}
    (stable : ∀ p, ¬authority.writable p → t.mem.read p = s.mem.read p) (ro : ∀ p, authority.executable p → ¬authority.writable p)
    (exec : ∀ i < byteLength bytes, canonical (ptr + BitVec.ofNat 64 i) = true ∧
      authority.executable (ptr + BitVec.ofNat 64 i)) (code : loaded bytes ptr s) :
    loaded bytes ptr t := by
  intro i hi
  exact (congrArg UInt8.ofBitVec (stable _ (ro _ (exec i hi).2))).trans (code i hi)

private theorem pool_word (h : Ready c s) (fixed : Unchanged c.req c.frame (view s) (view t))
    (off : Nat) (fit : off+8 ≤ 40) :
    constantWord t c.mul off = constantWord s c.mul off := by
  unfold constantWord
  rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64,BitVec.ofNat_add,← BitVec.add_assoc]
  exact fixed.word h.constants.valid h.constants.away h.constants.frozen off fit

theorem Ready.transport (h : Ready c s)
    (stable : ∀ p, ¬c.auth.writable p → t.mem.read p = s.mem.read p)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  have words : correctionConstants t c.mul = correctionConstants s c.mul := by
    unfold correctionConstants
    rw [pool_word h same 0 (by decide),pool_word h same 8 (by decide),
      pool_word h same 16 (by decide),pool_word h same 24 (by decide)]
  refine ⟨h.layout,h.product,h.constants,h.poolAligned,?_,h.mulExec,h.poolRead,
    by rw [words];exact h.modulusMatches,(pool_word h same 32 (by decide)).trans h.inverseMatches,
    preserveCode (s := s) (t := t) stable h.rights.separate h.rights.code h.code,
    h.rights,h.read,h.write,h.addition,h.subtraction,
    preserveCode (s := s) (t := t) stable h.rights.separate h.addRights.code h.addCode,
    preserveCode (s := s) (t := t) stable h.rights.separate h.subRights.code h.subCode,h.addRights,h.subRights⟩
  intro i hi
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ h.product.valid i hi
  exact (congrArg UInt8.ofBitVec (stable _ (h.rights.separate _ (h.mulExec _ hit).2))).trans (h.mulCode i hi)

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t :=
  h.transport path.keeps_unwritable same

def captured (c : Context) := Crypto.ChaCha20.X86_64.execute (setup c.adx) c.entry

def rootData (c : Context) := values c.req.roots (view c.entry) (2^c.req.k)

structure Active (c : Context) (s : Cpu) : Prop where
  ready : Ready c s
  saved : ∀ p, c.frame.savedArea.Contains p → (view s).cells p = (view (captured c)).cells p
  stable : Represents (cells c.req.roots (view s)) (rootData c)
  frame : Unchanged c.req c.frame (view c.entry) (view s)

theorem Active.step (a : Active c s) (path : c.Path s es t)
    (same : Preserved c.req c.frame (view s) (view t)) : Active c t := by
  refine ⟨a.ready.next path same.frame,fun p hp => (same.saved p hp).trans (a.saved p hp),?_,
    a.frame.trans same.frame⟩
  intro i hi
  have l := a.ready.layout
  have hit := l.valid.root (i := i) hi
  have z := l.root hi
  have keep := same.frame.limbs z.valid
    (fun p hp => l.apart p (.inl (hit p hp.2)) hp.1)
    (fun p hp h => l.valid.fixed p (hit p h) hp) (Nat.le_of_eq z.width.symm)
  exact (congrArg Crypto.P256.ModAdd.Words.value keep).trans (a.stable i hi)

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
    Active c t := a.step path (.same (by unfold view;rw [equal]))

#print axioms Active.step
end Crypto.Kzg.Fft.X86_64
