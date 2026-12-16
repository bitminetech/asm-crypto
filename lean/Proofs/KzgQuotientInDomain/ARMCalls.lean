import Proofs.KzgQuotientInDomain.ARMArgs

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def receiver (base : Address) (c : Site) := base + BitVec.ofInt 64 (delta c)
def link (base : Address) (c : Site) := base + BitVec.ofNat 64 (site c + 4)

theorem position (c : Site) : startPC c + argSize c = site c := by cases c <;> rfl

theorem Prepared.positioned {c : Site} {base : Address} {s t : State}
    (h : Prepared c s t) (pc : s.pc = base + BitVec.ofNat 64 (startPC c)) :
    t.pc = base + BitVec.ofNat 64 (site c) := by
  rw [h.2.2.2.1,pc,BitVec.add_assoc,← BitVec.ofNat_add,position]

def entered (c : Site) (u : State) := execute (callAt (site c) (delta c)) u

theorem invoke (c : Site) (s : State) :
    runDecoded (arguments c ++ callCode c) s = entered c (runDecoded (arguments c) s) := by
  rw [Crypto.Poly1305.ARM64.run_append,call_bytes]
  rfl

theorem transfer (base : Address) (c : Site) (u : State)
    (pc : u.pc = base + BitVec.ofNat 64 (site c)) :
    let t := entered c u
    t.pc = receiver base c ∧ t.readReg64 .lr = link base c ∧ t.sp = u.sp ∧ t.mem = u.mem ∧
    t.status = u.status ∧ ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  have target : u.pc + BitVec.ofInt 64 (delta c - site c) = receiver base c := by
    rw [pc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,← add_sub_assoc,add_sub_cancel_left]
    rfl
  simp only [entered,callAt,Crypto.Poly1305.ARM64.call_state,target,link]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc,
      BitVec.add_assoc,BitVec.ofNat_add]
  · intro i ne
    simp [State.setPC,State.writeReg64,RegFile.write,ne]

end Crypto.Kzg.QuotientInDomain.ARM64
