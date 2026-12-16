import Proofs.KzgFft.Prepared
import Proofs.KzgFft.RISCVEntryTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

theorem Initialized.regs (u : Initialized c (captured c)) (l : Layout c.req c.frame)
    (inputs : c.req.Inputs (view c.entry)) (out : Outside c.frame.area (view c.entry) (savedMemory c.entry)) :
    Registers c (captured c) :=
  ⟨u.stack,u.vals,u.size.trans ((l.length_same out).trans inputs.size),u.roots,
    u.flag.trans ((l.flag_same out).trans inputs.direction)⟩

structure Opened (c : Context) : Prop where
  init : Initialized c (captured c)
  path : c.Path c.entry (entryEvents c) (captured c)
  away : Outside c.frame.area (view c.entry) (view (captured c))
  inputs : c.req.Inputs (view c.entry)
  running : Running c (captured c)

theorem Ready.opened (h : Ready c c.entry) (inputs : c.req.Inputs (view c.entry)) (alive : Live c.entry) : Opened c := by
  obtain ⟨path,e,away⟩ := h.reserve alive
  have a : Active c (captured c) :=
    ⟨h.next path (.stack away),fun _ _ => rfl,h.layout.roots_before away inputs,.stack away⟩
  exact ⟨e,path,away,inputs,a,e.regs h.layout inputs h.outside⟩

theorem Active.saved_ok (u : Initialized c (captured c)) (h : Active c s) : Saved c.entry s := by
  intro p hp
  have eq := h.saved p hp
  rw [u.memory] at eq
  exact eq

#print axioms Ready.opened
end Crypto.Kzg.Fft.RISCV64
