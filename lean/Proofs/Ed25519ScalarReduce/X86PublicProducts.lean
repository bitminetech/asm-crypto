import Proofs.Ed25519ScalarReduce.X86WholeTrace

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

open X86 Crypto.Baseline
open Crypto.P256.ModMul.X86_64 (PublicPointers)
open Crypto.X86_64.LocalReplay (observe)

structure SamePublic (s t : Cpu) : Prop where
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem SamePublic.snapshot {s t : Cpu} (same : SamePublic s t) :
    (snapshotRegion s).base = (snapshotRegion t).base :=
  congrArg (fun p : Val => p - 184#64) same.stack

theorem SamePublic.scratch {s t : Cpu} (same : SamePublic s t) : scratchRegion s = scratchRegion t :=
  congrArg (fun p : Val => (⟨p - 240#64, 240⟩ : Region)) same.stack

theorem SamePublic.output_region {s t : Cpu} (same : SamePublic s t) : outputRegion s = outputRegion t :=
  congrArg (fun p : Val => (⟨p, 32⟩ : Region)) same.output

private theorem raw_reordered_pointers {s t : Cpu}
    (stack : ScalarMul.X86_64.linkRegion s = ScalarMul.X86_64.linkRegion t)
    (result : ScalarMul.X86_64.resultRegion s = ScalarMul.X86_64.resultRegion t)
    (left : ScalarMul.X86_64.leftRegion s = ScalarMul.X86_64.leftRegion t)
    (right : ScalarMul.X86_64.rightRegion s = ScalarMul.X86_64.rightRegion t)
    (table : ScalarMul.X86_64.tableRegion s = ScalarMul.X86_64.tableRegion t) :
    PublicPointers (ScalarMul.X86_64.reordered s) (ScalarMul.X86_64.reordered t) :=
  ⟨congrArg Region.base stack, congrArg Region.base result, congrArg Region.base left,
    congrArg Region.base right, congrArg Region.base table⟩

private theorem internal_pointers {base : Val} {s t u v : Cpu} {l r o : Nat}
    (pa : ProductGeometry base s u l r o) (pb : ProductGeometry base t v l r o)
    (same : SamePublic s t) :
    PublicPointers (ScalarMul.X86_64.reordered u) (ScalarMul.X86_64.reordered v) := by
  apply raw_reordered_pointers
  · rw [pa.link, pb.link, same.scratch]
  · rw [pa.result, pb.result, same.scratch]
  · rw [pa.left, pb.left, same.scratch]
  · rw [pa.right, pb.right]
  · rw [pa.table, pb.table]

theorem lower_product_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    observe ScalarMul.X86_64.code (lowerEntry base a.cpu) =
      observe ScalarMul.X86_64.code (lowerEntry base b.cpu) := by
  have pointers := internal_pointers a.lower_geometry b.lower_geometry same
  have trace := ScalarMul.X86_64.public_trace a.lower_input b.lower_input pointers
  rwa [lower_input_state a, lower_input_state b] at trace

theorem upper_product_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    observe ScalarMul.X86_64.code (upperEntry base a.cpu) =
      observe ScalarMul.X86_64.code (upperEntry base b.cpu) := by
  obtain ⟨_, ap, aa⟩ := a.upper_entry_path
  obtain ⟨_, bp, ba⟩ := b.upper_entry_path
  have pointers := internal_pointers (a.upper_geometry aa) (b.upper_geometry ba) same
  have trace := ScalarMul.X86_64.public_trace (a.upper_child aa ap) (b.upper_child ba bp) pointers
  rwa [upper_input_state a aa ap, upper_input_state b ba bp] at trace

theorem final_product_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ab : SumBounds base a.cpu) (bb : SumBounds base b.cpu) :
    observe ScalarMul.X86_64.code (finalEntry base a.cpu) =
      observe ScalarMul.X86_64.code (finalEntry base b.cpu) := by
  obtain ⟨_, ap, aa⟩ := a.final_entry_path ab
  obtain ⟨_, bp, ba⟩ := b.final_entry_path bb
  obtain ⟨_, aSum⟩ := a.sum_run ab
  obtain ⟨_, bSum⟩ := b.sum_run bb
  have ga := a.final_geometry aa
  have gb := b.final_geometry ba
  have pointers : PublicPointers (ScalarMul.X86_64.reordered (finalEntry base a.cpu))
      (ScalarMul.X86_64.reordered (finalEntry base b.cpu)) := by
    apply raw_reordered_pointers
    · rw [ga.link, gb.link, same.scratch]
    · rw [ga.result, gb.result, same.output_region]
    · rw [ga.left, gb.left, same.scratch]
    · rw [ga.right, gb.right, same.scratch]
    · rw [ga.table, gb.table]
  exact ScalarMul.X86_64.public_trace
    (a.final_child aa ap (a.final_right_bound aa aSum.stack ap))
    (b.final_child ba bp (b.final_right_bound ba bSum.stack bp)) pointers

end Crypto.Ed25519.ScalarReduce.X86_64
