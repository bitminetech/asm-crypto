import Proofs.KzgFft.RISCVAdmission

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

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.RISCV64 (Invocation codeRegion inputRegion)

open Crypto.KzgBitReversal.RISCV64 (NativeResult)
variable {es : List (List Access)}

structure StageEntry (c : Context) (s : CPU) : Prop where
  running : Running c s
  pc : s.pc = c.base + 52#64
  data : Represents (cells c.req.state (view s))
    (permute (values c.req.state (view c.entry) (2^c.req.k)))

theorem Dispatched.resume (a : Dispatched c s) (r : ReversalImage c) (path : c.Path s es t)
    (ans : NativeResult (a.invocation r) t) : StageEntry c t := by
  have l := a.active.ready.layout
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := c.req.k) (stride := 32)
    (s.reg 10#5) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.reg 10#5) (view s).read8) at eq
  rw [a.state] at eq
  have rev : Reversed c.req.state (view s) (view t) c.req.k := eq
  have data := rev.rep (l.before a.away a.opened.inputs)
  have keep : Preserved c.req c.frame (view s) (view t) := by
    apply Preserved.external (a := c.req.state) l _ (fun _ hp => hp)
    intro p hf hx
    rw [← a.arena_eq] at hx
    exact ans.outside p hx
  have active := a.active.step path keep
  refine ⟨⟨active,⟨(ans.saved 2#5 (by decide +kernel)).trans a.stack,?_,?_,?_,?_⟩⟩,ans.returns.trans a.ret,data⟩
  · exact (ans.saved 9#5 (by decide +kernel)).trans a.vals
  · exact (ans.saved 18#5 (by decide +kernel)).trans a.size
  · exact (ans.saved 19#5 (by decide +kernel)).trans a.roots
  · exact (ans.saved 20#5 (by decide +kernel)).trans a.flag

theorem prefix_public {d : Context} (same : Public c d) (h : Ready c c.entry) (k : Ready d d.entry)
    (lc : Live c.entry) (ld : Live d.entry) (a : Opened c) (b : Opened d) :
    prefixEvents c = prefixEvents d ∧ (prefixEvents c).length ≤ 25 := by
  obtain ⟨eq,cost⟩ := entry_public same h k lc ld
  have pc : (captured c).pc = (captured d).pc := by rw [a.init.pc,b.init.pc,same.base]
  rw [prefixEvents,prefixEvents,List.length_append]
  constructor
  · rw [eq]
    rw [reverseEvents,reverseEvents,reversalCall_bytes]
    simp (config := {decide := true}) [observations,Op.accesses,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
      Crypto.X25519.Invert.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]
  · exact Nat.add_le_add_right cost 1

#print axioms Dispatched.resume
#print axioms prefix_public
end Crypto.Kzg.Fft.RISCV64
