import Proofs.Secp256k1Sign.SeedPlacement
import Proofs.Secp256k1Sign.RISCVSeedScalars
import Proofs.Secp256k1Sign.RISCVConstants

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations observations_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps observations

open Crypto.Kzg.FrFromDigest (digestAt)

structure Material (s t : CPU) : Prop where
  placed : SeedPlacement s.mem t.mem (s.reg 2) (s.reg 9)
    (scalarWords s).value (digestAt s.mem (s.reg 18))
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 730#64
  output : t.reg 19 = s.reg 19
  pool : t.reg 25 = s.reg 25

theorem material_placed {s a b c t : CPU}
    (apart : ClearOfLocals (s.reg 9) (s.reg 2))
    (prep : ScalarsPrepared s a) (emit : SeedWrite.Written a b) (pad : SeedPadded b c)
    (copy : KeyPrefix c t 32) :
    Material s t := by
  have bs := (emit.saved 2 (by decide)).trans prep.stack
  have cs := pad.stack.trans bs
  have key : c.reg 9 = s.reg 9 :=
    (pad.saved 9 (by decide)).trans ((emit.saved 9 (by decide)).trans prep.key)
  have last : Relocated c.mem t.mem (s.reg 9) (s.reg 2 + 121#64) := by
    rw [← key,← cs]
    exact ⟨fun i => copy.byte _ i.isLt,copy.outside,copy.perm⟩
  have written : Emitted a.mem c.mem (s.reg 2 + 153#64) (scalarWords a) := by
    rw [pad.memory,emit.memory,prep.stack]
    exact emitted_words _ _ _
  constructor
  · apply place_seed (fixed := false) apart prep.slots _ _ written last
    · rfl
    · exact prep.words
  · exact copy.stack.trans cs
  · simp [copy.pc,pad.pc,emit.pc,prep.pc,BitVec.add_assoc]
  · rw [copy.saved 19 (by decide) (by decide),pad.saved 19 (by decide),emit.saved 19 (by decide),prep.output]
  · rw [copy.saved 25 (by decide) (by decide),pad.saved 25 (by decide),emit.saved 25 (by decide),prep.pool]

def scalarState (s : CPU) := runOps seedScalarSetup s
def secondState (s : CPU) := runOps SeedWrite.emit (scalarState s)
def thirdState (s : CPU) := runOps seedPad (secondState s)
def materialState (s : CPU) := keyState (thirdState s) 32
def initialState (s : CPU) := runOps constantsCode (materialState s)

structure SeedInputs (s : CPU) : Prop where
  key : ClearOfLocals (s.reg 9) (s.reg 2)
  hash : ClearOfLocals (s.reg 18) (s.reg 2)
  digest : DigestReady (runOps (storeWords 424 2 2) s)

theorem SeedInputs.scalars {s : CPU} (h : SeedInputs s) :
    ScalarsPrepared s (scalarState s) := by
  apply scalar_setup_effect h.digest
  intro i
  have := h.hash i
  bv_omega

theorem SeedInputs.cursor {s : CPU} (_ : SeedInputs s) : (thirdState s).reg 6 = 0 :=
  (pad_effect (secondState s)).cursor

theorem SeedInputs.clear {s : CPU} (h : SeedInputs s) :
    Separate32 ((thirdState s).reg 9) (keyDest (thirdState s)) := by
  have e : SeedWrite.Written (scalarState s) (secondState s) := SeedWrite.emit_effect _
  have p : SeedPadded (secondState s) (thirdState s) := pad_effect _
  unfold keyDest
  rw [p.stack,p.saved 9 (by decide),e.saved 9 (by decide),e.saved 2 (by decide),h.scalars.key,h.scalars.stack]
  intro i
  have := h.key i
  bv_omega

theorem material_effect {s : CPU} (h : SeedInputs s) :
    Material s (materialState s) := by
  exact material_placed h.key h.scalars (SeedWrite.emit_effect _) (pad_effect _)
    (key_prefix _ h.cursor h.clear 32 (by decide))

structure Initialized (base : BitVec 64) (s t : CPU) : Prop where
  frame : SigningFrame t.mem (s.reg 2) (scalarWords s).value (hashed s)
  nonce : MacState t.mem (s.reg 2) k0 v0
    (seedMaterial (digestAt s.mem (s.reg 9)) (digestAt s.mem (s.reg 18)))
  outside : ∀ q, 1000 ≤ (q - s.reg 2).toNat → t.mem.cells q = s.mem.cells q
  perm : t.mem.perm = s.mem.perm
  stack : t.reg 2 = s.reg 2
  pc : t.pc = base + 1414#64
  output : t.reg 19 = s.reg 19
  pool : t.reg 25 = s.reg 25

theorem initialize_signer {s : CPU} {base : BitVec 64} (h : SeedInputs s)
    (pc : s.pc = base + 460#64)
    (pool : s.reg 25 = primePool base + 104#64)
    (apart : TableApart (s.reg 2) (primePool base))
    (table : SourceTable s.mem (primePool base)) :
    Initialized base s (initialState s) := by
  have e := material_effect h
  have c : ConstantsReady base (materialState s) (initialState s) :=
    constants_effect (by rw [e.pc,pc,BitVec.add_assoc];rfl) (e.pool.trans pool)
      (by rw [e.stack];exact apart)
  obtain ⟨n,loads,mem⟩ := c.loads
  rw [e.stack] at loads mem
  obtain ⟨frame,nonce,zero,perm,outside⟩ := e.placed.ready apart table loads false mem
  exact ⟨frame,nonce,outside,perm,c.stack.trans e.stack,c.pc,
    c.output.trans e.output,c.pool.trans e.pool⟩

end Crypto.Secp256k1.Sign.RISCV64
