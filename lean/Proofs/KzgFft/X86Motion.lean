import Proofs.KzgFft.X86Edges

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false

variable {c : Context} {s t : Cpu} {e : Edge} {o a b i : Address}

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


theorem Running.canonical_at (h : Running c s) (off : Nat) (small : off ≤ 442) :
    canonical (c.base + BitVec.ofNat 64 off) = true := by
  apply (h.active.ready.rights.code off _).1
  have bound : 442 < Crypto.Keccak256.byteLength (instructions c.adx) := by
    cases c.adx <;> decide +kernel
  exact Nat.lt_of_le_of_lt small bound

structure Motion (c : Context) (s t : Cpu) (o a b i : Address) : Prop where
  running : Running c t
  pc : t.rip = s.rip + o
  depth : t.regs.get .r14 = a
  stride : t.regs.get .r15 = b
  index : localWord t 32 = i
  outside : Outside c.frame.area (view s) (view t)

theorem move (h : Running c s) (site : s.rip = c.base + BitVec.ofNat 64 e.entry)
    (u : Control s (e.result s) o a b s.mem) :
    Motion c s (e.result s) o a b (localWord s 32) ∧ (e.result s).mem = s.mem := by
  obtain ⟨live,mem,pc,sp,vals,size,roots,flag,dep,mult⟩ := u
  have g := h.regs
  have path := e.path h site live
  have next : Running c (e.result s) := ⟨h.active.same path mem,
    ⟨sp.trans g.stack,vals.trans g.vals,size.trans g.size,roots.trans g.roots,flag.trans g.flag⟩,live,h.target,h.resume⟩
  exact ⟨⟨next,pc,dep,mult,by rw [localWord,localWord,mem,sp],by unfold view;rw [mem];exact fun _ _ => rfl⟩,mem⟩

theorem tick (h : Running c s) (site : s.rip = c.base + BitVec.ofNat 64 e.entry)
    (u : Control s (e.result s) o a b (s.mem.writeSize .q (counter s) i)) :
    Motion c s (e.result s) o a b i := by
  obtain ⟨live,mem,pc,sp,vals,size,roots,flag,dep,mult⟩ := u
  have g := h.regs
  have path := e.path h site live
  have z := space h.active.ready.layout (d := 32) (by decide) (by decide)
  have same : view (e.result s) = (view s).write64 (cell c 32).base i := by
    rw [view,view,mem,Crypto.X86_64.byteView_write64,counter,g.stack,cell_eq]
  have keep : Preserved c.req c.frame (view s) (view (e.result s)) := by
    rw [same]
    exact z.preserves _ _
  have next : Running c (e.result s) := ⟨h.active.step path keep,
    ⟨sp.trans g.stack,vals.trans g.vals,size.trans g.size,roots.trans g.roots,flag.trans g.flag⟩,live,h.target,h.resume⟩
  exact ⟨next,pc,dep,mult,assigned h.regs next.regs _ _ same,by rw [same];exact z.local _ _⟩

namespace Joint
variable {w : Joint} {s : States} {p q : Boundary}

theorem matched (e : Edge) (before : ∀ z, Running (w.ctx z) (s z))
    (site : ∀ z, (s z).rip = (w.ctx z).base + BitVec.ofNat 64 e.entry)
    (after : ∀ z, Running (w.ctx z) (e.result (s z)))
    (samePC : (e.result (s false)).rip = (e.result (s true)).rip) :
    ∃ es : Events, w.model.path s es (fun z => e.result (s z)) ∧ es.length ≤ 8 := by
  have pc : (s false).rip = (s true).rip := by rw [site,site,w.agreement.base]
  have sp : (s false).regs.get .rsp = (s true).regs.get .rsp := by
    rw [(before false).regs.stack,(before true).regs.stack,w.agreement.stack]
  obtain ⟨eq,bound⟩ := e.equal_trace pc sp (before false).live (before true).live
  refine ⟨_,?_,bound⟩
  intro z
  have a := e.path (before z) (site z) (after z).live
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
end Crypto.Kzg.Fft.X86_64
