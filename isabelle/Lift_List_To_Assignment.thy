theory Lift_List_To_Assignment
  imports Main
begin

definition lift_fn :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "lift_fn n f_list = (\<lambda>ass. f_list (map ass [0..<n]))"

lemma lift_has_support:
  "(\<forall>v<n. ass v = ass' v) \<Longrightarrow> lift_fn n f_list ass = lift_fn n f_list ass'"
  unfolding lift_fn_def
proof -
  assume a: "\<forall>v<n. ass v = ass' v"
  have "map ass [0..<n] = map ass' [0..<n]"
  proof (rule nth_equalityI)
    show "length (map ass [0..<n]) = length (map ass' [0..<n])" by simp
  next
    fix i assume "i < length (map ass [0..<n])"
    hence "i < n" by simp
    thus "map ass [0..<n] ! i = map ass' [0..<n] ! i" using a by simp
  qed
  thus "f_list (map ass [0..<n]) = f_list (map ass' [0..<n])" by (rule arg_cong)
qed

end
