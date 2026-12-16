import Proofs.KzgQuotientInDomain.Reset
import Proofs.KzgQuotientInDomain.X86ResetTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (Event)}

structure ResetRun (c : Context) (s t : Cpu) (es : List (Event)) : Prop where
  path : c.Path s es t
  after : AtIndex c t 0 (startPC .diff)
  clear : Reset c.req c.frame (view s) (view t)

theorem reset_run (h : Running c s) (p : s.rip = link c.base .batch) :
    ResetRun c s (reset s) (clearEvents s) := by
  have path := reset_path h p
  have r := h.regs
  have l := h.active.ready.layout

  obtain ⟨regs,pc,m,live⟩ := clear_effect s h.live
  have mem : view (reset s) = (writeWords (view s) c.req.result (fun _ => 0) 4).write64 (counter s) 0 := by
    rw [r.dest] at m
    exact m
  have stored : Reset c.req c.frame (view s) (view (reset s)) := by
    rw [mem,r.counter_eq]
    have only := tick_outside l 0 (writeWords (view s) c.req.result (fun _ => 0) 4)
    have a := space l
    exact Reset.make l (Preserved.stack only a.inside a.saved) fun q hit => only q (mt (a.inside q) hit)
  have saved : Registers c.entry (reset s) := by
    unfold reset
    constructor <;> rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly | exact r.value |
      exact r.roots | exact r.factors
  refine ⟨path,⟨⟨h.active.step path stored.stable,saved,live,h.mulCode,h.target,h.resume⟩,?_,?_⟩,stored⟩
  · rw [reset,pc,p,link,BitVec.add_assoc];rfl
  · rw [saved.index_eq]
    change (view (reset s)).read64 _ = _
    rw [mem,r.counter_eq]
    simpa [writeWords] using Crypto.HMACSHA256.ARM64.writeWords_word
      (writeWords (view s) c.req.result (fun _ => 0) 4) (cell c.entry).base (fun _ => 0) 1 0 (by decide) (by decide)

theorem reset_pair (h : Running c s) (g : Running d t) (same : Public c d)
    (a : s.rip = link c.base .batch) (b : t.rip = link d.base .batch) :
    ∃ u v es, ResetRun c s u es ∧ ResetRun d t v es ∧ es.length ≤ 6 := by
  obtain ⟨e,n⟩ := reset_trace h g same (by rw [a,b,same.base])
  exact ⟨_,_,_,reset_run h a,by rw [e];exact reset_run g b,n⟩

end Crypto.Kzg.QuotientInDomain.X86_64
