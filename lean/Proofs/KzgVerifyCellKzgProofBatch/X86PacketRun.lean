import Proofs.KzgVerifyCellKzgProofBatch.X86PacketSupply

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

variable {z y m n : Cpu} {p : Address} {xs ys : Events}

def cost (c : Context) := 131 + seriesCost c

def frontLog (s u m : Cpu) := firstLog s u ++ lastLog m

structure Resources (c : Context) (l : Layout) (v : Input) (p : Address) (s : Cpu) : Prop where
  front : ∃ u m, Front c l v p s u m
  body : ∀ {u m}, Front c l v p s u m → Supply c l v p (finish m)

inductive Run (c : Context) (l : Layout) (v : Input) (p : Address) (s : Cpu) :
    Events → Cpu → Prop where
  | mk {u m log t} (beginning : Front c l v p s u m)
      (build : Built c l v p (finish m) log t) :
      Run c l v p s (frontLog s u m ++ log) t

attribute [local irreducible] finish

theorem Resources.pair (h : Resources c l v p s) (g : Resources c l v p t) :
    ∃ log r f, Run c l v p s log r ∧ Run c l v p t log f := by
  obtain ⟨u,m,d⟩ := h.front
  obtain ⟨w,n,e⟩ := g.front
  obtain ⟨first,_,last,_⟩ := d.paired e
  obtain ⟨xs,r,f,a,b⟩ := (h.body d).pair (g.body e)
  have same : frontLog s u m = frontLog t w n := congrArg₂ List.append first last
  refine ⟨_,_,f,.mk d a,?_⟩
  rw [same]
  exact .mk e b

theorem Run.bound (h : Run c l v p s xs t) : xs.length ≤ cost c := by
  cases h with
  | mk d build =>
    obtain ⟨_,one,_,two⟩ := d.paired d
    rw [frontLog,List.length_append,List.length_append,one,two]
    exact Nat.add_le_add_left build.bound _

theorem Run.result (h : Run c l v p s xs t) :
    t.rip = c.base + 2299#64 ∧ Bank l p t ∧
    t.regs.get .r12 = Assembly.pairs (l.scratch v) := by
  cases h with
  | mk _ build => exact build.result

theorem Run.packet (h : Run c l v (stack z).body s xs t) (room : Table.Room l v (stack z))
    (points : Assembly.Terms v (l.scratch v) (byteView s.mem) a)
    (settings : TrustedSetupOfBytes.Settings l.settings (byteView s.mem) v.setup) :
    Packet (Assembly.pairs (l.scratch v)) (byteView t.mem) v a := by
  cases h with
  | mk d build =>
    obtain ⟨one,two⟩ := d.data room.space.valid
      (room.space.valid.workspace room.ready.space) points settings
    exact build.packet room one two

theorem Run.outside (h : Run c l v (stack z).body s xs t) (room : Table.Room l v (stack z))
    (q : Address) (free : ¬(stack z).full.Contains q)
    (away : ¬(l.scratch v).Contains q) : (byteView t.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | mk d build =>
    refine (build.outside room q free away).trans ?_
    rw [d.result.2.2.2]
    exact Assembly.prepared_frame (room.space.valid.workspace room.ready.space) q away

#print axioms Resources.pair
#print axioms Run.bound
#print axioms Run.result
#print axioms Run.packet
#print axioms Run.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
