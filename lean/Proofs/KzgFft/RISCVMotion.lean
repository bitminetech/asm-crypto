import Proofs.KzgFft.RISCVEdges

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

variable {c : Context} {s t : CPU} {e : Edge} {o a b i : Address}

theorem RequestFit (c : Context) (l : Layout c.req c.frame) : c.req.n < 2^64 := by
  have h := l.valid.fit
  omega

theorem inc_word (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := by
  rw [BitVec.ofNat_add]

theorem next_test {i n : Nat} (fit : n < 2^64) (hi : i < n) :
    (BitVec.ofNat 64 i + 1#64 < BitVec.ofNat 64 n) ↔ i+1 < n := by
  rw [inc_word,BitVec.lt_def,word_nat fit,word_nat (by omega)]

theorem test_zero {i : Nat} (hi : 0 < i) (fit : i < 2^64) : BitVec.ofNat 64 i ≠ 0#64 := by
  intro h
  have eq := congrArg BitVec.toNat h
  rw [word_nat fit] at eq
  change i = 0 at eq
  omega


structure Motion (c : Context) (s t : CPU) (o a b i : Address) : Prop where
  running : Running c t
  pc : t.pc = s.pc + o
  depth : t.reg 21#5 = a
  stride : t.reg 22#5 = b
  index : t.reg 23#5 = i
  outside : Outside c.frame.area (view s) (view t)

theorem move (h : Running c s) (site : s.pc = c.base + BitVec.ofNat 64 e.entry)
    (u : Control s (e.result s) o a b i) :
    Motion c s (e.result s) o a b i ∧ (e.result s).mem = s.mem := by
  obtain ⟨mem,pc,sp,_,vals,size,roots,flag,dep,mult,ix,_⟩ := u
  have g := h.regs
  have path := e.path h site
  have next : Running c (e.result s) := ⟨h.active.same path mem,
    ⟨sp.trans g.stack,vals.trans g.vals,size.trans g.size,roots.trans g.roots,flag.trans g.flag⟩⟩
  exact ⟨⟨next,pc,dep,mult,ix,by unfold view;rw [mem];exact fun _ _ => rfl⟩,mem⟩

namespace Joint
variable {w : Joint} {s : States} {p q : Boundary}

theorem matched (e : Edge) (before : ∀ z, Running (w.ctx z) (s z))
    (site : ∀ z, (s z).pc = (w.ctx z).base + BitVec.ofNat 64 e.entry)
    (after : ∀ z, Running (w.ctx z) (e.result (s z)))
    (samePC : (e.result (s false)).pc = (e.result (s true)).pc) :
    ∃ es : Events, w.model.path s es (fun z => e.result (s z)) ∧ es.length ≤ 8 := by
  have pc : (s false).pc = (s true).pc := by rw [site,site,w.agreement.base]
  obtain ⟨eq,bound⟩ := e.equal_trace pc
  refine ⟨_,?_,bound⟩
  intro z
  have a := e.path (before z) (site z)
  cases z
  · exact a
  · rw [eq];exact a

theorem edge (e : Edge) (atStart : w.model.holds s p) (loc : offset p = e.entry)
    (atEnd : ∀ z, At (w.ctx z) (e.result (s z)) q) :
    w.model.Step s (fun z => e.result (s z)) := by
  obtain ⟨es,path,cost⟩ := matched (s := s) (w := w) e (fun z => (atBoth atStart z).running)
    (fun z => by rw [(atBoth atStart z).pc,loc]) (fun z => (atEnd z).running)
    (by rw [(atEnd false).pc,(atEnd true).pc,w.agreement.base])
  exact ⟨es,path,cost.trans (show 8 ≤ limit by unfold limit;omega)⟩

end Joint
end Crypto.Kzg.Fft.RISCV64
