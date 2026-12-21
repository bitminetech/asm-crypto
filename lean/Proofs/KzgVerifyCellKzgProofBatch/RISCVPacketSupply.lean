import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketResult

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.Kzg.G1Fft.RISCV64.Session
variable {p : Address}

structure Supply (c : Context) (l : Layout) (v : Input) (p : Address) (s : CPU) : Prop where
  neg : Nonempty (Negate c l v p s)
  difference : ∀ (d : Negate c l v p s) {xs t},
    Neg.Serial d.child xs t → Permit c false l v p t
  sum : ∀ (d : Negate c l v p s) {xs ys t u}, Neg.Serial d.child xs t →
    Addition c false l v p t ys u → Permit c true l v p u
  twist : ∀ (d : Negate c l v p s) {xs ys fs t u m}, Neg.Serial d.child xs t →
    Addition c false l v p t ys u → Addition c true l v p u fs m → Nonempty (Twist c l v p m)

inductive Built (c : Context) (l : Layout) (v : Input) (p : Address) (s : CPU) :
    Events → CPU → Prop where
  | mk {xs ys fs gs t u m n} (r : Series c l v p s xs ys fs gs t u m n) :
    Built c l v p s (seriesLog c s t u m xs ys fs gs) n

theorem Supply.pair (h : Supply c l v p s) (g : Supply c l v p w) :
    ∃ log m n, Built c l v p s log m ∧ Built c l v p w log n := by
  obtain ⟨d⟩ := h.neg
  obtain ⟨e⟩ := g.neg
  obtain ⟨xs,t,i,one,two,_⟩ := d.paired e
  obtain ⟨ys,u,j,sub,sub'⟩ := (h.difference d one).pair (g.difference e two)
  obtain ⟨fs,m,k,add,add'⟩ := (h.sum d one sub).pair (g.sum e two sub')
  obtain ⟨a⟩ := h.twist d one sub add
  obtain ⟨b⟩ := g.twist e two sub' add'
  obtain ⟨gs,n,r,neg,neg',_⟩ := a.paired b
  have first : Series c l v p s xs ys fs gs t u m n := ⟨d,one,sub,add,a,neg⟩
  have other : Series c l v p w xs ys fs gs i j k r := ⟨e,two,sub',add',b,neg'⟩
  refine ⟨_,_,r,.mk first,?_⟩
  rw [first.same other]
  exact .mk other

variable {xs : Events} {z : CPU}

theorem Built.bound (h : Built c l v p s xs t) : xs.length ≤ seriesCost c := by
  cases h with
  | mk r => exact r.bound

theorem Built.result (h : Built c l v p s xs t) :
    t.pc = c.base + 1310#64 ∧ Bank l p t ∧
    t.reg 26 = Assembly.pairs (l.scratch v) := by
  cases h with
  | mk r => exact r.returned

theorem Built.packet (h : Built c l v (stack z).body s xs t) (room : Table.Room l v (stack z))
    (initial : Assembly.Powered v (l.scratch v) s.mem a)
    (setup : TrustedSetupOfBytes.Settings l.settings s.mem v.setup) :
    Packet (Assembly.pairs (l.scratch v)) t.mem v a := by
  cases h with
  | mk r => exact r.packet room initial setup

theorem Built.outside (h : Built c l v (stack z).body s xs t) (room : Table.Room l v (stack z))
    (q : Address) (free : ¬(stack z).full.Contains q)
    (away : ¬(l.scratch v).Contains q) : t.mem.cells q = s.mem.cells q := by
  cases h with
  | mk r => exact r.outside room q free away

#print axioms Supply.pair
#print axioms Built.bound
#print axioms Built.result
#print axioms Built.packet
#print axioms Built.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
