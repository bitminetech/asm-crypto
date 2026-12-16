import Proofs.KzgQuotientInDomain.X86Args

namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)

def receiver (adx : Bool) (base : Address) (c : Site) := base + BitVec.ofInt 64 (delta adx c)
def link (base : Address) (c : Site) := base + BitVec.ofNat 64 (site c + 5)

theorem position (c : Site) : startPC c + argSize c = site c := by cases c <;> rfl

theorem Prepared.positioned {c : Site} {base : Address} {s t : Cpu}
    (h : Prepared c s t) (pc : s.rip = base + BitVec.ofNat 64 (startPC c)) :
    t.rip = base + BitVec.ofNat 64 (site c) := by
  rw [h.2.2.2.1,pc,BitVec.add_assoc,← BitVec.ofNat_add,position]

def entered (adx : Bool) (base : Address) (c : Site) (u : Cpu) := called base (site c) (delta adx c) u

theorem invoke (adx : Bool) (base : Address) (c : Site) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (startPC c)) (live : s.ms = none)
    (ok : canonical (receiver adx base c) = true) :
    execute (arguments adx c ++ callCode adx c) s = entered adx base c (execute (arguments adx c) s) := by
  rw [Crypto.Poly1305.X86_64.execute_append,call_bytes]
  have h := prepare_effect adx c s live
  exact call_effect base (site c) (delta adx c) _ (h.positioned pc) h.2.2.2.2.2.2.1 ok

theorem transfer (adx : Bool) (base : Address) (c : Site) (u : Cpu) :
    let t := entered adx base c u
    t.rip = receiver adx base c ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (link base c) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp [entered,called,link,receiver,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)

end Crypto.Kzg.QuotientInDomain.X86_64
