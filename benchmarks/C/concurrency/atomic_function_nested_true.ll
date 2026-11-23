; ModuleID = 'atomic_function_nested_true.c'
source_filename = "atomic_function_nested_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local void @__VERIFIER_atomic_inner() #0 !dbg !15 {
  %1 = load i32, ptr @x, align 4, !dbg !18
  %2 = add nsw i32 %1, 0, !dbg !19
  store i32 %2, ptr @x, align 4, !dbg !20
  ret void, !dbg !21
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__VERIFIER_atomic_outer() #0 !dbg !22 {
  store i32 1, ptr @x, align 4, !dbg !23
  call void @__VERIFIER_atomic_inner(), !dbg !24
  store i32 0, ptr @x, align 4, !dbg !25
  ret void, !dbg !26
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @a(ptr noundef %0) #0 !dbg !27 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !32, !DIExpression(), !33)
  call void @__VERIFIER_atomic_outer(), !dbg !34
  ret ptr null, !dbg !35
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @b(ptr noundef %0) #0 !dbg !36 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !37, !DIExpression(), !38)
  %3 = load i32, ptr @x, align 4, !dbg !39
  %4 = icmp eq i32 %3, 1, !dbg !41
  br i1 %4, label %5, label %6, !dbg !42

5:                                                ; preds = %1
  call void @reach_error(), !dbg !43
  br label %6, !dbg !43

6:                                                ; preds = %5, %1
  ret ptr null, !dbg !44
}

declare void @reach_error() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !45 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !48, !DIExpression(), !52)
    #dbg_declare(ptr %3, !53, !DIExpression(), !54)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @a, ptr noundef null) #3, !dbg !55
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @b, ptr noundef null) #3, !dbg !56
  %6 = load i32, ptr %2, align 4, !dbg !57
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !58
  %8 = load i32, ptr %3, align 4, !dbg !59
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !60
  ret i32 0, !dbg !61
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "atomic_function_nested_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "588537ae5ef8ebc1c4365733a37c67ae")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "__VERIFIER_atomic_inner", scope: !3, file: !3, line: 7, type: !16, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!16 = !DISubroutineType(types: !17)
!17 = !{null}
!18 = !DILocation(line: 7, column: 42, scope: !15)
!19 = !DILocation(line: 7, column: 44, scope: !15)
!20 = !DILocation(line: 7, column: 40, scope: !15)
!21 = !DILocation(line: 7, column: 49, scope: !15)
!22 = distinct !DISubprogram(name: "__VERIFIER_atomic_outer", scope: !3, file: !3, line: 8, type: !16, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!23 = !DILocation(line: 8, column: 40, scope: !22)
!24 = !DILocation(line: 8, column: 45, scope: !22)
!25 = !DILocation(line: 8, column: 74, scope: !22)
!26 = !DILocation(line: 8, column: 79, scope: !22)
!27 = distinct !DISubprogram(name: "a", scope: !3, file: !3, line: 9, type: !28, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !31)
!28 = !DISubroutineType(types: !29)
!29 = !{!30, !30}
!30 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!31 = !{}
!32 = !DILocalVariable(name: "p", arg: 1, scope: !27, file: !3, line: 9, type: !30)
!33 = !DILocation(line: 9, column: 15, scope: !27)
!34 = !DILocation(line: 9, column: 20, scope: !27)
!35 = !DILocation(line: 9, column: 47, scope: !27)
!36 = distinct !DISubprogram(name: "b", scope: !3, file: !3, line: 10, type: !28, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !31)
!37 = !DILocalVariable(name: "p", arg: 1, scope: !36, file: !3, line: 10, type: !30)
!38 = !DILocation(line: 10, column: 15, scope: !36)
!39 = !DILocation(line: 10, column: 24, scope: !40)
!40 = distinct !DILexicalBlock(scope: !36, file: !3, line: 10, column: 24)
!41 = !DILocation(line: 10, column: 26, scope: !40)
!42 = !DILocation(line: 10, column: 24, scope: !36)
!43 = !DILocation(line: 10, column: 32, scope: !40)
!44 = !DILocation(line: 10, column: 47, scope: !36)
!45 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 11, type: !46, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !31)
!46 = !DISubroutineType(types: !47)
!47 = !{!5}
!48 = !DILocalVariable(name: "t1", scope: !45, file: !3, line: 12, type: !49)
!49 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !50, line: 27, baseType: !51)
!50 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!51 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!52 = !DILocation(line: 12, column: 13, scope: !45)
!53 = !DILocalVariable(name: "t2", scope: !45, file: !3, line: 12, type: !49)
!54 = !DILocation(line: 12, column: 17, scope: !45)
!55 = !DILocation(line: 13, column: 3, scope: !45)
!56 = !DILocation(line: 14, column: 3, scope: !45)
!57 = !DILocation(line: 15, column: 16, scope: !45)
!58 = !DILocation(line: 15, column: 3, scope: !45)
!59 = !DILocation(line: 16, column: 16, scope: !45)
!60 = !DILocation(line: 16, column: 3, scope: !45)
!61 = !DILocation(line: 17, column: 3, scope: !45)
